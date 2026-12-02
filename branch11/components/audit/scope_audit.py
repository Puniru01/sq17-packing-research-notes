#!/usr/bin/env python3
"""Exact scope and feasibility controls for the entire SQ17 (1,1) branch.

Standard library only. No attempt to turn a circle-relaxation witness into
an actual square packing. Uses every pair for each stated square control.
"""
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import argparse,hashlib,json,time
try:
    import resource
except ImportError:
    resource=None

HERE=Path(__file__).resolve().parent


def need(ok,msg):
    if not ok:raise ValueError(msg)


def direction(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)


def cross(a,b,p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])


def inside(poly,p):
    return all(cross(a,b,p)>=0 for a,b in zip(poly,poly[1:]+poly[:1]))


def square_check(poses,side):
    walls=[];pairs=[]
    def rad(p,n):
        c,s=p[2:];x,y=n
        return (abs(c*x+s*y)+abs(-s*x+c*y))/2
    for i,p in enumerate(poses):
        x,y,c,s=p;need(c*c+s*s==1,'nonunit direction')
        m=(abs(c)+abs(s))/2
        for v in (x-m,y-m,side-x-m,side-y-m):walls.append(v)
    for i,j in combinations(range(len(poses)),2):
        a,b=poses[i],poses[j];d=(b[0]-a[0],b[1]-a[1])
        axes=[a[2:],(-a[3],a[2]),b[2:],(-b[3],b[2])]
        gaps=[abs(n[0]*d[0]+n[1]*d[1])-rad(a,n)-rad(b,n) for n in axes]
        pairs.append({'i':i,'j':j,'max_gap':str(max(gaps)),
                      'gaps_in_actual_axis_order':[str(v) for v in gaps]})
    need(min(walls)>=0 and min(F(p['max_gap']) for p in pairs)>=0,'not a real packing at stated side')
    return {'wall_checks':len(walls),'pair_checks':len(pairs),'minimum_wall_margin':str(min(walls)),
            'minimum_pair_margin':str(min(F(p['max_gap']) for p in pairs)), 'pair_records':pairs}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',type=Path,default=HERE/'BRANCH_CONTROL_INPUT.json')
    ap.add_argument('--out',type=Path,default=HERE/'SCOPE_AUDIT_CERTIFICATE.json')
    args=ap.parse_args();start=time.perf_counter()
    raw=args.input.read_bytes();data=json.loads(raw)
    base=data['geometry_input'];S=F(base['S']);L=F(base['L']);U=F(base['U'])
    a=F(447,500);cut=S-a;rho=F(1,100)
    labels=base['actual_square_labels'];need(labels==[0,4,6,2,1,12,7,3,14,5,18,20,8,21,9,13,11],'labels changed')
    polys=[[(F(x),F(y)) for x,y in p] for p in base['cells']]
    ref=[tuple(F(v) for v in p) for p in base['poses']]
    need(sum(1<<j for j in labels)==3439615,'mask changed')
    for i,j in enumerate(labels):need(inside(polys[j],ref[i][:2]),'U cell mismatch')
    ucheck=square_check(ref,U)
    bottom=(0,1,12,5,4);top=(3,9,14,15,7)
    def partition(poses,side):
        bs=[poses[i][1]>a for i in bottom]
        ts=[poses[i][1]<side-a for i in top]
        return [bs.index(True)+1,ts.index(True)+1],bs,ts
    u_branch_S,bs,ts=partition(ref,S)
    u_branch_U,_,_=partition(ref,U)
    need(u_branch_S==u_branch_U==[3,2],'U must not be in targeted branch')
    whole_y0_excess=a-ref[0][1]-rho
    whole_y3_excess=ref[3][1]-cut-rho
    need(whole_y0_excess>F('.38') and whole_y3_excess>F('.38'),'whole branch outside N')

    # Independent proof arithmetic for the new left-chain angle necessity.
    ids=(0,2,8,3);xb=[];yb=[]
    for i in ids:
        poly=polys[labels[i]]
        xb.append((max(F(1,2),min(x for x,y in poly)),min(S-F(1,2),max(x for x,y in poly))))
        yb.append((max(F(1,2),min(y for x,y in poly)),min(S-F(1,2),max(y for x,y in poly))))
    yb[0]=(max(yb[0][0],a),yb[0][1]);yb[-1]=(yb[-1][0],min(yb[-1][1],cut))
    need(all(yb[k][1]<=yb[k+1][0] for k in range(3)),'left y ordering')
    M=max(abs(x-y) for k in range(3) for x,y in product(xb[k],xb[k+1]))
    D=max(yb[k+1][1]-yb[k][0] for k in range(3))
    q=F(107,2500)
    horizontal_cap=M*(1-q*q/2)+D*q
    need(D-M*q>0 and horizontal_cap<1 and q*M<1,'normal exclusion bounds')
    variations=[sum(abs(x[k+1]-x[k]) for k in range(3)) for x in product(*xb)]
    variation=max(variations);span_lower=3-q*variation;span_upper=cut-a
    need(variation==F(653,250) and span_lower>span_upper,'angle lemma contradiction')

    # A genuine four-square control: endpoints move inward but the four
    # squares alone can still pack. This does not include the other13.
    sub_ids=[0,2,8,3]
    sub=[tuple(F(v) for v in row) for row in data['left_four_actual_poses']]
    for i,p in zip(sub_ids,sub):need(inside(polys[labels[i]],p[:2]),'four-square cell mismatch')
    need(sub[0][1]>a and sub[3][1]<cut,'four-square strict branch failure')
    subcheck=square_check(sub,S)
    need(F(subcheck['minimum_wall_margin'])>0 and F(subcheck['minimum_pair_margin'])>0,'strict four-square control')

    # Full17 circle relaxation control, rounded rationally before verification.
    centers=[tuple(F(v) for v in row) for row in data['circle_centers']]
    eps=F(data['circle_box_halfwidth'])
    boxes=[(x-eps,x+eps,y-eps,y+eps) for x,y in centers]
    walls=[];cell=[];distance=[]
    for i,b in enumerate(boxes):
        xl,xh,yl,yh=b
        walls.extend((xl-F(1,2),yl-F(1,2),S-F(1,2)-xh,S-F(1,2)-yh))
        for x,y in product((xl,xh),(yl,yh)):
            for p,qv in zip(polys[labels[i]],polys[labels[i]][1:]+polys[labels[i]][:1]):
                cell.append(cross(p,qv,(x,y)))
    need(min(walls)>0 and min(cell)>0,'nondegenerate relaxation cell/wall box failed')
    for i,j in combinations(range(17),2):
        p,b=boxes[i],boxes[j]
        dx=max(F(0),p[0]-b[1],b[0]-p[1]);dy=max(F(0),p[2]-b[3],b[2]-p[3])
        distance.append({'i':i,'j':j,'squared_distance_minus_one_lower':str(dx*dx+dy*dy-1)})
    mindist=min(F(r['squared_distance_minus_one_lower']) for r in distance)
    branch_margin=min(boxes[0][2]-a,cut-boxes[3][3])
    need(mindist>0 and branch_margin>0,'strict branch circle box failed')

    # This particular circle box is NOT a true square survivor. Pair0/2
    # already contradicts actual support and square0's true left wall.
    hmax=2*boxes[0][1];csprod=(hmax*hmax-1)/2
    need(csprod/F('.7')<F('.137'),'initial square0 sine bound')
    need(1-F('.137')**2>F('.9905')**2,'square0 cosine bootstrap')
    need(csprod/F('.9905')<F('.097'),'square0 sine cap')
    dxmax=boxes[2][1]-boxes[0][0];dymax=boxes[2][3]-boxes[0][2]
    co,si=direction(F(1,40))
    need(dxmax*dxmax+dymax*dymax<((1+co+si)/2)**2,'relative angle via pair0/2 distance')
    need(si<F('.05'),'relative sine bound')
    sinecap=F('.097')+F('.05')
    pair_axis_cap=max(dxmax+sinecap*dymax,dymax+sinecap*dxmax)
    need(pair_axis_cap<1,'actual square0/2 could separate')

    out={'schema':'SQ17-LAST11-SCOPE-AUDIT-v1','status':'PASS','input_sha256':hashlib.sha256(raw).hexdigest(),
      'S':str(S),'L':str(L),'U':str(U),'actual_mask':3439615,'canonical_mask':1900015,
      'actual_square_labels':labels,
      'target_branch':{'bottom_order':list(bottom),'top_order':list(top),'first_witness_positions':[1,1],
          'strict_inequalities':['y0>447/500','y3<378153/100000'],
          'other_fifteen_centers':'only their original closed polygons and actual square walls/nonoverlap',
          'closed_superset':['y0>=447/500','y3<=378153/100000'],
          'boundary_ownership':'equality is outside this strict branch; retain other first-witness positions'},
      'U_control':{'packing_checks':ucheck,'branch_using_S_cuts':u_branch_S,'branch_using_U_cuts':u_branch_U,
                   'bottom_strict_tests':bs,'top_strict_tests':ts,'is_counterexample_at_S':False},
      'whole_branch_outside_N':{'square0_y_excess_over_allowed_local_error_strictly_greater_than':str(whole_y0_excess),
                               'square3_y_excess_over_allowed_local_error_strictly_greater_than':str(whole_y3_excess)},
      'independently_checked_angle_lemma':{'left_square_indices':list(ids),'nearest_horizontal_sine_cut':str(q),
          'claim':'at least one listed square has absolute nearest-horizontal sine>q; valid even on the closed branch superset',
          'M':str(M),'D':str(D),'horizontal_projection_upper':str(horizontal_cap),
          'horizontal_strict_margin':str(1-horizontal_cap),'total_horizontal_variation_upper':str(variation),
          'required_vertical_span_if_all_small':str(span_lower),'available_vertical_span':str(span_upper),
          'strict_contradiction_gap':str(span_lower-span_upper),
          'four_disjoint_open_complements':[{'first_large_angle_square':i,'previous_indices_small':list(ids[:k])}
                                           for k,i in enumerate(ids)]},
      'actual_four_left_square_control':{'square_indices':sub_ids,'poses':[[str(v) for v in p] for p in sub],
          'checks':subcheck,'scope':'real4-square subpacking in strict(1,1); not a17-square counterexample'},
      'full17_circle_relaxation_box':{'halfwidth':str(eps),'boxes_in_square_order':[[str(v) for v in b] for b in boxes],
          'box_convention':['xmin','xmax','ymin','ymax'],'minimum_wall_margin':str(min(walls)),
          'minimum_cell_cross_product_margin':str(min(cell)),'minimum_squared_pair_margin':str(mindist),
          'minimum_strict_branch_margin':str(branch_margin),'all136_pair_records':distance,
          'status':'circle/center relaxation only; NOT an actual-square survivor',
          'actual_pair_0_2_obstruction':{'square0_sine_strict_cap':'97/1000','relative_halfangle_strict_cap':'1/40',
             'all_actual_axis_absolute_projection_upper':str(pair_axis_cap),
             'support_sum_lower_bound':'1','strict_gap':str(1-pair_axis_cap)}},
      'symmetry':{'safe_unshifted_partner_mask':3727103,'map':'(x,y)->(y,x)',
           'transferred_strict_inequalities':['x0>447/500','x3<378153/100000'],
           'L_minus_S':str(L-S),'other_template_maps':'do not automatically preserve unshifted cells; tau_S=tau_L−(L−S)b'},
      'whole_target_branch_excluded':False,'whole_occupancy_classes_removed':0,'lean_run':False}
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    print('PASS scope, labels and U branch:',u_branch_S,flush=True)
    print('PASS entire target branch lies outside both corner reference center boxes',flush=True)
    print('PASS independently checked left-angle necessity; exact gap:',span_lower-span_upper,flush=True)
    print('PASS genuine four-square left control; walls/pairs:',subcheck['minimum_wall_margin'],subcheck['minimum_pair_margin'],flush=True)
    print('PASS rational full17 circle product box; all136 squared-distance margins>=',mindist,flush=True)
    print('IMPORTANT this circle box fails true square pair0/2; actual-axis strict gap:',1-pair_axis_cap,flush=True)
    print('Whole target branch exclusion NOT established by this audit; whole occupancy count gain0; Lean not run',flush=True)
    peak_rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss if resource else 'unavailable on this platform'
    print('Seconds',time.perf_counter()-start,'peak_RSS_KiB',peak_rss,flush=True)


if __name__=='__main__':main()
