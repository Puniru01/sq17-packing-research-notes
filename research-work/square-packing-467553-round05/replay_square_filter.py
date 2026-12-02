"""Independent NumPy interval and bit-mask solver for specified occupied cells.

Unlike rotation_cell_filter.js, projection bounds here use the endpoint chord
and a rational bound on its radial deficit. Python fractions determine all
angular constants; NumPy accelerates exact signed 64-bit arithmetic.
"""

import argparse
from fractions import Fraction as F
from math import ceil, floor
import numpy as np
from polygon_wall_filter import cells, domains


K = 100000
FACTOR = 10000000


def unit(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def sub(v, w):
    return v[0]*w[0]+v[1]*w[1], v[1]*w[0]-v[0]*w[1]


def h_lower(lo,hi):
    if any(lo[i]*hi[i] <= 0 for i in range(2)):
        return K
    return floor(K*min(sum(map(abs,lo)),sum(map(abs,hi))))


def orientations(n, subs):
    stops = [F(-415+(830*i)//n,1000) for i in range(n+1)]
    ranges, coords = [], []
    for a,b in zip(stops,stops[1:]):
        ranges.append((unit(a),unit(b)))
        step=(b-a)/subs
        small=[]
        for j in range(subs+1):
            c,s=unit(a+step*j)
            small.append((floor(K*c),ceil(K*c),floor(K*s),ceil(K*s)))
        # theta=2*atan(t) is 2-Lipschitz. On a t-interval of width step,
        # cos(angular_half_width) >= 1-step^2/2. Any vector on the unit
        # arc equals a point of the endpoint chord scaled by at most its
        # reciprocal.
        multiplier=ceil(FACTOR/(1-step*step/2))
        coords.append((small,multiplier))
    separations = [[500*(K+h_lower(sub(a,d),sub(b,c))) for c,d in ranges] for a,b in ranges]
    wall_widths = [h_lower(a,b) for a,b in ranges]
    return coords,separations,wall_widths


def term(lo,hi,a,b):
    return (np.minimum(np.minimum(lo*a,hi*a),np.minimum(lo*b,hi*b)),
            np.maximum(np.maximum(lo*a,hi*a),np.maximum(lo*b,hi*b)))


def upper_components(x0,x1,y0,y1,orient):
    endpoints,multiplier=orient
    wide = np.zeros_like(x0)
    for cl,ch,sl,sh in endpoints:
        xc,xc1=term(x0,x1,cl,ch);ys,ys1=term(y0,y1,sl,sh)
        xs,xs1=term(x0,x1,-sh,-sl);yc,yc1=term(y0,y1,cl,ch)
        wide=np.maximum(wide,np.maximum.reduce([-(xc+ys),xc1+ys1,-(xs+yc),xs1+yc1]))
    return (wide*multiplier+FACTOR-1)//FACTOR


def masks(matrix):
    return [int.from_bytes(row.tobytes(),'little') for row in np.packbits(matrix,axis=1,bitorder='little')]


def check(labels,mesh,n,subs,limit,pair_cache=None):
    polys=cells(); bs=[np.array(domains(polys[z],mesh),dtype=np.int64) for z in labels]
    orientations_,gaps,heights=orientations(n,subs)
    ns=[len(b) for b in bs]; constraints={}; touching=[[] for _ in labels]
    initial=[]
    for b in bs:
        west,east,bot,top=(b[:,i] for i in range(4))
        wall=np.minimum.reduce([east,4676-west,top,4676-bot])
        initial.append(masks(np.stack([h*1000<=2*wall*K for h in heights]).reshape(1,-1))[0])
    for i,v in enumerate(bs):
        for j,w in enumerate(bs[:i]):
            key=labels[i],labels[j]
            if pair_cache is not None and key in pair_cache:
                pair=pair_cache[key]
                if pair:
                    touching[i].append(j);touching[j].append(i)
                    constraints[i,j],constraints[j,i]=pair
                continue
            x0=v[:,0:1]-w[:,1];x1=v[:,1:2]-w[:,0]
            y0=v[:,2:3]-w[:,3];y1=v[:,3:4]-w[:,2]
            far=np.maximum(np.maximum(x0,-x1),0)**2+np.maximum(np.maximum(y0,-y1),0)**2>=2000000
            if np.all(far):
                if pair_cache is not None:pair_cache[key]=None
                continue
            ax=np.maximum(-x0,x1);ay=np.maximum(-y0,y1)
            ok=(ax*ax+ay*ay>=1000000)&(np.maximum(ax,ay)>=v[:,4:5]+w[:,4])
            for r in (v[:,4:5],w[:,4]):
                ok &= np.maximum(ax-r,0)**2+np.maximum(ay-r,0)**2>=250000
            bounds=[upper_components(x0,x1,y0,y1,t) for t in orientations_]
            table=np.empty((n,ns[i],n,ns[j]),dtype=np.bool_)
            for a in range(n):
                for b in range(n):
                    table[a,:,b,:]=far|(ok&(np.maximum(bounds[a],bounds[b])>=gaps[a][b]))
            if table.all():
                if pair_cache is not None:pair_cache[key]=None
                continue
            touching[i].append(j);touching[j].append(i)
            constraints[i,j]=masks(table.reshape(n*ns[i],n*ns[j]))
            constraints[j,i]=masks(table.transpose(2,3,0,1).reshape(n*ns[j],n*ns[i]))
            if pair_cache is not None:pair_cache[key]=(constraints[i,j],constraints[j,i])

    nodes=0
    def search(d,queue):
        nonlocal nodes
        nodes+=1
        if nodes>limit:return 'budget'
        while queue:
            j=queue.pop()
            for i in touching[j]:
                bits=d[i]; live=0; compat=constraints[i,j]
                while bits:
                    b=bits & -bits
                    if compat[b.bit_length()-1]&d[j]:live|=b
                    bits-=b
                if not live:return 'excluded'
                if live!=d[i]:
                    d[i]=live
                    if i not in queue:queue.append(i)
        active=[(v.bit_count(),i) for i,v in enumerate(d) if v.bit_count()>1]
        if not active:return 'relaxation feasible'
        _,i=min(active);bits=d[i]
        while bits:
            b=bits & -bits;bits-=b
            child=d.copy();child[i]=b
            ret=search(child,[i])
            if ret!='excluded':return ret
        return 'excluded'
    return search(initial,list(range(len(labels)))),nodes


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mesh',type=int,default=65)
    p.add_argument('--angles',type=int,default=8)
    p.add_argument('--subs',type=int,default=4)
    p.add_argument('--cap',type=int,default=10000)
    p.add_argument('--all-cores',action='store_true')
    p.add_argument('labels',nargs='*',type=int)
    args=p.parse_args()
    if args.all_cores:
        from itertools import groupby
        from wall_core_counts import CORES
        for (mesh,n),group in groupby(CORES,lambda c:c[:2]):
            cache={}
            for _,_,labels in group:
                result=check(labels,mesh,n,args.subs,args.cap,cache)
                print(labels,result,flush=True)
                if result[0]!='excluded': raise SystemExit(1)
    elif args.labels:
        print(check(args.labels,args.mesh,args.angles,args.subs,args.cap))
    else:
        p.error('give occupied labels or --all-cores')
