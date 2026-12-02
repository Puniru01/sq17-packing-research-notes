"""Angle-aware exact polygon/wall outer-enclosure CSP for SQ17 occupied cells.

Refines the provided Round05 filter: every angle state uses the actual cell
polygon intersected with its mesh box and its four necessary wall bounds.
Projection maxima are taken over that clipped polygon, not its bounding box.
All proof comparisons are exact integers/rationals; NumPy int64 accelerates
small integers whose explicit worst-case bound is below 2**63.
"""
from __future__ import annotations
import argparse,json,time
from fractions import Fraction as F
from math import floor,ceil
from pathlib import Path
import numpy as np

UNIT=100000
K=100000
FACTOR=10000000
FRAME=467600


def unit(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)

def dotdiff(p,q):
    return p[0]*q[0]+p[1]*q[1],p[1]*q[0]-p[0]*q[1]

def h_lower(p,q):
    if any(p[i]*q[i]<=0 for i in range(2)):return K
    return floor(K*min(sum(map(abs,p)),sum(map(abs,q))))

def cut(poly,axis,bound,above):
    if not poly:return []
    out=[]
    def inside(p):return p[axis]>=bound if above else p[axis]<=bound
    for p,q in zip(poly,poly[1:]+poly[:1]):
        ip,iq=inside(p),inside(q)
        if ip:out.append(p)
        if ip!=iq:
            t=(bound-p[axis])/(q[axis]-p[axis])
            out.append(tuple(p[k]+t*(q[k]-p[k]) for k in (0,1)))
    return list(dict.fromkeys(out))

def clipped(poly,l,r,d,u):
    for axis,bound,above in [(0,l,True),(0,r,False),(1,d,True),(1,u,False)]:
        poly=cut(poly,axis,bound,above)
        if not poly:return []
    return poly

def pack(matrix):
    return [int.from_bytes(row.tobytes(),'little') for row in np.packbits(matrix,axis=1,bitorder='little')]

class Solver:
    def __init__(self,cells_file,mesh=65,angles=10,subs=4):
        assert isinstance(mesh,int) and mesh>0 and 1<=angles<=830 and subs>=1
        self.mesh,self.n,self.subs=mesh,angles,subs
        self.cells=json.loads(Path(cells_file).read_text())
        if isinstance(self.cells,dict):
            self.cells=json.loads(self.cells['cells_json_text'])
        self.cells=[[(F(x),F(y)) for x,y in p] for p in self.cells]
        self.stops=[F(-415+(830*i)//angles,1000) for i in range(angles+1)]
        self.ranges=[(unit(a),unit(b)) for a,b in zip(self.stops,self.stops[1:])]
        self.heights=[h_lower(a,b) for a,b in self.ranges]
        self.gaps=[[UNIT//2*(K+h_lower(dotdiff(a,d),dotdiff(b,c))) for c,d in self.ranges] for a,b in self.ranges]
        self.vectors=[];self.dir_indices=[];self.multipliers=[]
        for a,b in zip(self.stops,self.stops[1:]):
            step=(b-a)/subs
            ids=[]
            for j in range(subs+1):
                c,s=unit(a+step*j)
                ids.append(len(self.vectors))
                self.vectors.append((floor(K*c),ceil(K*c),floor(K*s),ceil(K*s)))
            self.dir_indices.append(ids)
            self.multipliers.append(ceil(FACTOR/(1-step*step/2)))
        assert 141422**2 >= 2*K*K
        self.upper_heights=[]
        for a,ids in enumerate(self.dir_indices):
            h=max(max(abs(self.vectors[k][0]),abs(self.vectors[k][1]))+max(abs(self.vectors[k][2]),abs(self.vectors[k][3])) for k in ids)
            self.upper_heights.append(min(141422,(h*self.multipliers[a]+FACTOR-1)//FACTOR))
        self.prepared={};self.pairs={};self.exact_polygons={}
        # Coordinate vertices lie in [0,FRAME], unit components in [-K,K].
        # Products below cannot overflow int64, including the radial multiplier.
        assert 8*FRAME*K*max(self.multipliers)<2**63
        self.timings={}

    def prepare(self,label):
        if label in self.prepared:return self.prepared[label]
        start=time.time();poly=self.cells[label]
        l0,r0=floor(1000*min(x for x,y in poly)),ceil(1000*max(x for x,y in poly))
        d0,u0=floor(1000*min(y for x,y in poly)),ceil(1000*max(y for x,y in poly))
        base=[]
        for l in range(l0,r0,self.mesh):
            for d in range(d0,u0,self.mesh):
                p=clipped(poly,F(l,1000),F(min(l+self.mesh,r0),1000),F(d,1000),F(min(d+self.mesh,u0),1000))
                if p:base.append(p)
        groups=[];all_bounds=[];all_angles=[];offsets=[0];all_exact=[]
        for a,h in enumerate(self.heights):
            wall=F(h,2*K)
            state=[]
            for p in base:
                q=clipped(p,wall,F(FRAME,UNIT)-wall,wall,F(FRAME,UNIT)-wall)
                if q:
                    # Outer boxes at each vertex; convex hull of these boxes
                    # contains the exact clipped polygon, including all edges.
                    v=[(floor(UNIT*x),ceil(UNIT*x),floor(UNIT*y),ceil(UNIT*y)) for x,y in q]
                    state.append(v);all_exact.append(q)
                    bounds=(min(z[0] for z in v),max(z[1] for z in v),min(z[2] for z in v),max(z[3] for z in v))
                    wall_upper=min(bounds[1],FRAME-bounds[0],bounds[3],FRAME-bounds[2])
                    height_upper=min(self.upper_heights[a],2*wall_upper)
                    inner=UNIT*UNIT//(2*height_upper)
                    all_bounds.append(bounds+(inner,))
                    all_angles.append(a)
            groups.append(state);offsets.append(offsets[-1]+len(state))
        total=offsets[-1]
        # support[d,sign-axis,state], with order +n,-n,+perp,-perp.
        support=np.empty((len(self.vectors),4,total),dtype=np.int64)
        flat=[v for group in groups for v in group]
        maxv=max((len(v) for v in flat),default=1)
        verts=np.empty((total,maxv,4),dtype=np.int64)
        for i,v in enumerate(flat):
            verts[i]=np.array(v+[v[-1]]*(maxv-len(v)),dtype=np.int64)
        x0,x1,y0,y1=(verts[:,:,i] for i in range(4))
        def interval(lo,hi,a,b):
            return np.minimum.reduce([lo*a,lo*b,hi*a,hi*b]),np.maximum.reduce([lo*a,lo*b,hi*a,hi*b])
        for k,(cl,ch,sl,sh) in enumerate(self.vectors):
            lo,hi=interval(x0,x1,cl,ch);ly,hy=interval(y0,y1,sl,sh)
            support[k,0]=np.max(hi+hy,axis=1);support[k,1]=np.max(-lo-ly,axis=1)
            lo,hi=interval(x0,x1,-sh,-sl);ly,hy=interval(y0,y1,cl,ch)
            support[k,2]=np.max(hi+hy,axis=1);support[k,3]=np.max(-lo-ly,axis=1)
        out=(np.array(all_bounds,dtype=np.int64),support,offsets)
        self.exact_polygons[label]=all_exact
        self.prepared[label]=out;self.timings['prepare_'+str(label)]=time.time()-start
        return out

    def pair(self,i,j):
        if (i,j) in self.pairs:return self.pairs[i,j]
        if i<j:
            self.pair(j,i);return self.pairs[i,j]
        v,sv,ov=self.prepare(i);w,sw,ow=self.prepare(j)
        if not len(v) or not len(w):
            ans=([0]*len(v),[0]*len(w));self.pairs[i,j]=ans[0];self.pairs[j,i]=ans[1];return ans[0]
        mindx=max(0,int(v[:,0].min()-w[:,1].max()),int(w[:,0].min()-v[:,1].max()))
        mindy=max(0,int(v[:,2].min()-w[:,3].max()),int(w[:,2].min()-v[:,3].max()))
        if mindx*mindx+mindy*mindy>=2*UNIT*UNIT:
            self.pairs[i,j]=self.pairs[j,i]=None;return None
        table=np.zeros((len(v),len(w)),dtype=np.bool_)
        for a in range(self.n):
            va=v[ov[a]:ov[a+1]]
            if not len(va):continue
            for b in range(self.n):
                wb=w[ow[b]:ow[b+1]]
                if not len(wb):continue
                x0=va[:,0:1]-wb[:,1];x1=va[:,1:2]-wb[:,0]
                y0=va[:,2:3]-wb[:,3];y1=va[:,3:4]-wb[:,2]
                ax=np.maximum(-x0,x1);ay=np.maximum(-y0,y1)
                ok=(ax*ax+ay*ay>=UNIT*UNIT)&(np.maximum(ax,ay)>=va[:,4:5]+wb[:,4])
                for radius in (va[:,4:5],wb[:,4]):
                    ok &= np.maximum(ax-radius,0)**2+np.maximum(ay-radius,0)**2>=(UNIT//2)**2
                far=np.maximum(np.maximum(x0,-x1),0)**2+np.maximum(np.maximum(y0,-y1),0)**2>=2*UNIT*UNIT
                wide=np.zeros((len(va),len(wb)),dtype=np.int64)
                for orient in set((a,b)):
                    z=np.zeros_like(wide)
                    for k in self.dir_indices[orient]:
                        for s in range(4):
                            z=np.maximum(z,sv[k,s,ov[a]:ov[a+1],None]+sw[k,s^1,None,ow[b]:ow[b+1]])
                    z=(z*self.multipliers[orient]+FACTOR-1)//FACTOR
                    wide=np.maximum(wide,z)
                table[ov[a]:ov[a+1],ow[b]:ow[b+1]]=far|(ok&(wide>=self.gaps[a][b]))
        if table.all():
            self.pairs[i,j]=self.pairs[j,i]=None
        else:
            self.pairs[i,j]=pack(table);self.pairs[j,i]=pack(table.T)
        return self.pairs[i,j]

    def solve(self,labels,cap=10000):
        labels=tuple(sorted(labels));start=time.time()
        for z in labels:self.prepare(z)
        support={};neighbors={z:[] for z in labels}
        for z in labels:
            for w in labels:
                if z==w:continue
                p=self.pair(z,w)
                if p is not None:support[z,w]=p;neighbors[z].append(w)
        initial={z:(1<<len(self.prepare(z)[0]))-1 for z in labels}
        nodes=0;witness=None;trace=[]
        if any(bits==0 for bits in initial.values()):
            return {'result':'excluded','nodes':0,'labels':labels,'reason':'empty initial domain'}
        def search(d,queue):
            nonlocal nodes,witness
            nodes+=1
            if nodes>cap:return 'budget'
            while queue:
                j=queue.pop()
                for i in neighbors[j]:
                    bits=d[i];live=0
                    while bits:
                        q=bits&-bits;bits-=q
                        if support[i,j][q.bit_length()-1]&d[j]:live|=q
                    if not live:return 'excluded'
                    if live!=d[i]:
                        d[i]=live
                        if i not in queue:queue.append(i)
            choices=[(bits.bit_count(),z) for z,bits in d.items() if bits.bit_count()>1]
            if not choices:
                witness={z:bits.bit_length()-1 for z,bits in d.items()};return 'relaxation feasible'
            _,z=min(choices);bits=d[z]
            while bits:
                q=bits&-bits;bits-=q;child=d.copy();child[z]=q
                r=search(child,[z])
                if r!='excluded':return r
            return 'excluded'
        result=search(initial,list(labels))
        out={'result':result,'nodes':nodes,'labels':labels,'mesh':self.mesh,'angles':self.n,'subs':self.subs,'frame':'1169/250','seconds':time.time()-start,'states':{z:len(self.prepared[z][0]) for z in labels}}
        if witness is not None:
            out['witness']={str(z):{'state':u,'box_units_1e5':self.prepared[z][0][u,:4].tolist(),'angle_interval':next([str(self.stops[a]),str(self.stops[a+1])] for a in range(self.n) if self.prepared[z][2][a]<=u<self.prepared[z][2][a+1])} for z,u in witness.items()}
        return out

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--cells',default=str(Path(__file__).resolve().parents[1]/'SQ17_R1_CERTIFICATE.json'));ap.add_argument('--mesh',type=int,default=65);ap.add_argument('--angles',type=int,default=10);ap.add_argument('--subs',type=int,default=4);ap.add_argument('--cap',type=int,default=10000);ap.add_argument('--output');ap.add_argument('labels',type=int,nargs='+');args=ap.parse_args()
    f=Solver(args.cells,args.mesh,args.angles,args.subs);out=f.solve(args.labels,args.cap)
    s=json.dumps(out,indent=2);print(s,flush=True)
    if args.output:Path(args.output).write_text(s+'\n')
