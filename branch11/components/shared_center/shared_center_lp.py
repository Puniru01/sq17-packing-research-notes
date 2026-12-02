#!/usr/bin/env python3
"""A rational shared-centre linear relaxation for ONE surviving outer box.

Every actual edge owner and both signs are retained before deriving necessary
linear inequalities. A Farkas certificate excludes only this saved box, never
the complete (1,1) branch. Generation uses scipy; replay uses only stdlib.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations,product
import argparse,hashlib,json,time
try:
    import resource
except ImportError:
    resource=None

LABELS=[0,4,6,2,1,12,7,3,14,5,18,20,8,21,9,13,11]
S=F(467553,100000)


def need(ok,msg):
    if not ok:raise ValueError(msg)


def direction(t):return (1-t*t)/(1+t*t),2*t/(1+t*t)


def nbounds(a,b):
    ca,sa=direction(a);cb,sb=direction(b)
    return (min(ca,cb),F(1) if a<=0<=b else max(ca,cb)),(sa,sb)


def mul_upper(a,b):return max(x*y for x,y in product(a,b))


def width_lower(a,b):
    p,q=direction(a),direction(b)
    if any(p[k]*q[k]<=0 for k in (0,1)):return F(1)
    return min(sum(map(abs,p)),sum(map(abs,q)))


def build(seed,cells):
    boxes=[];angles=[]
    for label in LABELS:
        row=seed['witness'][str(label)]
        boxes.append([F(z,100000) for z in row['box_units_1e5']])
        angles.append(tuple(F(z) for z in row['angle_interval']))
    inequalities=[];pair_records=[]
    def add(coeff,rhs,tag):
        inequalities.append({'coefficients':{str(i):str(v) for i,v in sorted(coeff.items()) if v},
                             'rhs':str(rhs),'tag':tag})
    for i,box in enumerate(boxes):
        for k in (0,1):
            add({2*i+k:F(-1)},-box[2*k],f'box_{i}_{k}_lower')
            add({2*i+k:F(1)},box[2*k+1],f'box_{i}_{k}_upper')
        h=width_lower(*angles[i])/2
        for k in (0,1):
            add({2*i+k:F(-1)},-h,f'wall_{i}_{k}_lower')
            add({2*i+k:F(1)},S-h,f'wall_{i}_{k}_upper')
        p=[tuple(F(v) for v in point) for point in cells[LABELS[i]]]
        area=sum(x*v-u*y for (x,y),(u,v) in zip(p,p[1:]+p[:1]))
        sign=1 if area>0 else -1
        for j,(a,b) in enumerate(zip(p,p[1:]+p[:1])):
            ex,ey=b[0]-a[0],b[1]-a[1]
            add({2*i:sign*ey,2*i+1:-sign*ex},sign*(ey*a[0]-ex*a[1]),f'cell_{i}_{j}')
    for i,j in combinations(range(17),2):
        ai,bi=angles[i];aj,bj=angles[j]
        rl=(aj-bi)/(1+aj*bi);rh=(bj-ai)/(1+bj*ai)
        need(rl<=rh,'relative angle order')
        gap=(1+width_lower(rl,rh))/2
        dx=(boxes[j][0]-boxes[i][1],boxes[j][1]-boxes[i][0])
        dy=(boxes[j][2]-boxes[i][3],boxes[j][3]-boxes[i][2])
        candidates=[]
        for owner in (i,j):
            cx,sy=nbounds(*angles[owner]);mid=direction(sum(angles[owner])/2)
            for perp in (0,1):
                bx,by=(cx,sy) if not perp else ((-sy[1],-sy[0]),cx)
                mx,my=mid if not perp else (-mid[1],mid[0])
                for sign in (-1,1):
                    nx=tuple(sorted(sign*z for z in bx));ny=tuple(sorted(sign*z for z in by))
                    upper=mul_upper(nx,dx)+mul_upper(ny,dy)
                    if upper>=gap:
                        candidates.append((nx,ny,(sign*mx,sign*my),owner,perp,sign))
        if not candidates:
            add({},F(-1),f'pair_{i}_{j}_no_axis')
        # For every possible true normal n, n.D>=gap. For a fixed a,
        # a.D >= gap-max_{candidate n,Dbox} (n-a).D. This implication
        # remains valid across the disjunction of actual separating axes.
        rows=[]
        for a in sorted(set(r[2] for r in candidates)):
            error=max(mul_upper((nx[0]-a[0],nx[1]-a[0]),dx)+
                      mul_upper((ny[0]-a[1],ny[1]-a[1]),dy)
                      for nx,ny,*_ in candidates)
            lower=gap-error
            add({2*i:a[0],2*i+1:a[1],2*j:-a[0],2*j+1:-a[1]},-lower,
                f'pair_{i}_{j}_common_normal_{len(rows)}')
            rows.append({'normal':[str(v) for v in a],'necessary_lower':str(lower)})
        pair_records.append({'squares':[i,j],'gap_lower':str(gap),
                             'candidate_axes':[[v[3],v[4],v[5]] for v in candidates],
                             'linear_rows':rows})
    return boxes,angles,inequalities,pair_records


def exact_combination(rows,weights,boxes):
    c=[F(0)]*34;rhs=F(0)
    for row,w in zip(rows,weights):
        need(w>=0,'negative Farkas weight')
        rhs+=w*F(row['rhs'])
        for k,v in row['coefficients'].items():c[int(k)]+=w*F(v)
    lows=[b[k] for b in boxes for k in (0,2)]
    highs=[b[k] for b in boxes for k in (1,3)]
    bound=sum(min(v*l,v*h) for v,l,h in zip(c,lows,highs))
    return {'weighted_coefficients':[str(v) for v in c],'weighted_rhs':str(rhs),
            'minimum_lhs_over_center_boxes':str(bound),'strict_contradiction':str(bound-rhs)}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',required=True,type=Path)
    ap.add_argument('--out',type=Path)
    ap.add_argument('--replay',type=Path)
    args=ap.parse_args();start=time.perf_counter()
    inp=json.loads(args.input.read_text());boxes,angles,rows,pairs=build(inp['outer_assignment'],inp['cells'])
    digest=hashlib.sha256(json.dumps(rows,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    if args.replay:
        cert=json.loads(args.replay.read_text())
        need(cert['linear_system_sha256']==digest,'linear system mismatch')
        need(cert['number_of_inequalities']==len(rows),'row count mismatch')
        need(cert['pair_axis_records']==pairs,'explanatory pair-axis records mismatch')
        weights=[F(0)]*len(rows)
        for index,value in cert['nonzero_weights']:
            need(0<=index<len(rows) and not weights[index],'duplicate/invalid weight')
            weights[index]=F(value)
        need(cert['active_inequality_tags']==[rows[i]['tag'] for i,w in enumerate(weights) if w],
             'active inequality tags mismatch')
        combo=exact_combination(rows,weights,boxes)
        need(combo==cert['exact_combination'],'exact residual mismatch')
        need(F(combo['strict_contradiction'])>0,'not an exclusion')
        print('PASS exact shared-center contradiction for saved outer box:',combo['strict_contradiction'])
        print('Scope: one outer assignment only; complete(1,1) remains open')
        return
    import numpy as np
    from scipy.optimize import linprog
    A=np.zeros((len(rows),34));b=np.array([float(F(r['rhs'])) for r in rows])
    for q,r in enumerate(rows):
        for k,v in r['coefficients'].items():A[q,int(k)]=float(F(v))
    primal=linprog(np.zeros(34),A_ub=A,b_ub=b,bounds=[(None,None)]*34,method='highs')
    print('Shared-center LP status:',primal.status,primal.message,'rows',len(rows),flush=True)
    if primal.status!=2:
        out={'status':'shared-center linear relaxation not excluded','LP_status':int(primal.status),
             'rows':len(rows),'scope':'one box only','seconds':time.perf_counter()-start}
        args.out.write_text(json.dumps(out,indent=2)+'\n');return
    dual=linprog(b,A_eq=np.vstack((A.T,np.ones(len(rows)))),b_eq=np.r_[np.zeros(34),1],
                 bounds=(0,None),method='highs')
    need(dual.success and dual.fun<0,'failed to find a dual ray')
    weights=[F(round(float(v)*10**12),10**12) for v in dual.x]
    combo=exact_combination(rows,weights,boxes)
    need(F(combo['strict_contradiction'])>0,'rounded dual not rigorous')
    cert={'schema':'SQ17-LAST11-ONE-BOX-SHARED-CENTER-LP-v1',
          'status':'one outer assignment excluded by exact linear-combination certificate',
          'scope':'does NOT exclude the full(1,1) branch or all residual states',
          'linear_system_sha256':digest,'number_of_inequalities':len(rows),
          'nonzero_weights':[[i,str(w)] for i,w in enumerate(weights) if w],
          'active_inequality_tags':[rows[i]['tag'] for i,w in enumerate(weights) if w],
          'exact_combination':combo,'pair_axis_records':pairs,'lean_run':False}
    args.out.write_text(json.dumps(cert,indent=2)+'\n')
    print('EXACT CERTIFICATE strict gap:',combo['strict_contradiction'],'weights',len(cert['nonzero_weights']),flush=True)
    print('Seconds:',time.perf_counter()-start,'maxRSSKiB:',
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss if resource else None)


if __name__=='__main__':main()
