#!/usr/bin/env python3
"""Exact label/symmetry audit, full-cell chain lemmas, and relaxation control.

No search over ordinary forbidden cores. All comparisons are Fractions.
The full 17-center witness is an incircle relaxation, NOT a square packing.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def need(test, description):
    if not test:
        raise ValueError(description)


def cross(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])


def contains(poly, p):
    return all(cross(a, b, p) >= 0 for a, b in zip(poly, poly[1:]+poly[:1]))


def radius(a, b, n, m):
    return (abs(a*n+b*m)+abs(a*m-b*n))/2


def square_margins(poses, side):
    need(all(a*a+b*b == 1 for x,y,a,b in poses), "unit directions")
    walls = [v-(abs(a)+abs(b))/2 for x,y,a,b in poses
             for v in (x, side-x, y, side-y)]
    gaps = []
    for p,q in combinations(poses,2):
        x,y,a,b = p; u,v,c,d = q
        gaps.append(max(abs((u-x)*n+(v-y)*m)
                        -radius(a,b,n,m)-radius(c,d,n,m)
                        for n,m in ((a,b),(-b,a),(c,d),(-d,c))))
    return min(walls), min(gaps) if gaps else F(0)


def transform(p, side, swap, fx, fy):
    x,y = p
    if swap: x,y = y,x
    return (side-x if fx else x, side-y if fy else y)


def transform_pose(p, side, swap, fx, fy):
    x,y = transform(p[:2],side,swap,fx,fy)
    a,b = p[2:]
    if swap: a,b = b,a
    if fx: a = -a
    if fy: b = -b
    return x,y,a,b


def clipped_box(poly, side):
    # Every cell used in the two chains is an axis-aligned rectangle.
    xs=[x for x,y in poly]; ys=[y for x,y in poly]
    need(set(poly)==set(product((min(xs),max(xs)),(min(ys),max(ys)))),
         "chain cell must be exactly rectangular")
    return max(F(1,2),min(xs)),min(side-F(1,2),max(xs)), \
        max(F(1,2),min(ys)),min(side-F(1,2),max(ys))


def main():
    data = json.loads((HERE/'geometry_input.json').read_text())
    polys = [[tuple(map(F,p)) for p in poly] for poly in data['cells']]
    for poly in polys:
        need(sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]))>0,
             "counterclockwise nondegenerate polygon")
        need(all(contains(poly,p) for p in poly), "convex exact polygon")
    poses = [tuple(map(F,p)) for p in data['poses']]
    L,S,U = (F(data[k]) for k in ('L','S','U'))
    delta = L-S
    labels = data['actual_square_labels']
    need(S < U < L, "side ordering")
    membership = [[j for j,p in enumerate(polys) if contains(p,q[:2])] for q in poses]
    need(membership==[[j] for j in labels], "actual U label assignment")
    need(len(set(labels))==17, "injective square-to-label assignment")
    mask = lambda ls: sum(1<<j for j in ls)
    need(mask(labels)==3439615, "actual mask")
    wall,pair = square_margins(poses,U)
    need(wall>0 and pair>0, "strict real U packing")
    s_wall,s_pair = square_margins(poses,S)
    need(s_wall<0 and s_pair>0, "U is not a packing at S")
    lookup = {frozenset(p):j for j,p in enumerate(polys)}
    names = {(0,0,0):'identity',(0,0,1):'reflect_y',
             (0,1,0):'reflect_x',(0,1,1):'half_turn',
             (1,0,0):'diagonal_swap',(1,0,1):'quarter_turn_cw',
             (1,1,0):'quarter_turn_ccw',(1,1,1):'antidiagonal'}
    images = []
    for swap,fx,fy in product((0,1),repeat=3):
        perm = [lookup[frozenset(transform(p,L,swap,fx,fy) for p in poly)]
                for poly in polys]
        need(sorted(perm)==list(range(24)), "D4 permutation")
        moved = [transform_pose(p,U,swap,fx,fy) for p in poses]
        actual_labels = [[j for j,poly in enumerate(polys) if contains(poly,p[:2])]
                         for p in moved]
        expected = [perm[j] for j in labels]
        need(actual_labels==[[j] for j in expected], "true U labels agree")
        mw,mp = square_margins(moved,U)
        need(mw==wall and mp==pair, "true U symmetry preserves exact margins")
        # Algebraic identity on all vertices, not a numerical symmetry test.
        for poly in polys:
            for p in poly:
                tL=transform(p,L,swap,fx,fy); tS=transform(p,S,swap,fx,fy)
                need(tS==(tL[0]-delta*fx,tL[1]-delta*fy), "true S shift formula")
        images.append({'name':names[swap,fx,fy], 'swap':swap,
                       'reflected_coordinates':[fx,fy], 'permutation':perm,
                       'mask':mask(expected),'square_ordered_labels':expected,
                       'preserves_frozen_labels_and_S_frame':not (fx or fy),
                       'true_S_translation_from_frozen':[str(-delta*fx),str(-delta*fy)],
                       'true_U_packing_control':'PASS'})
    need(min(z['mask'] for z in images)==1900015, "canonical representative")
    canonical=next(z for z in images if z['mask']==1900015)
    need(canonical['name']=='antidiagonal', "canonical map")
    swap_perm=next(z for z in images if z['name']=='diagonal_swap')['permutation']
    frame_safe_pairs=sorted({tuple(sorted((z['mask'],
                              mask(swap_perm[j] for j in z['square_ordered_labels']))))
                              for z in images})
    need(len(frame_safe_pairs)==4, "four frame-safe pairs")
    # A unique interior label can drift under a genuine true-S symmetry.
    # This is a real one-square control, not a continuous packing claim.
    drift_source=(F(2993,1500)-delta/2,F(7,2))
    drift_target=transform(drift_source,S,1,1,1)
    drift_source_tags=[j for j,p in enumerate(polys) if contains(p,drift_source)]
    drift_target_tags=[j for j,p in enumerate(polys) if contains(p,drift_target)]
    need(drift_source_tags==[5] and drift_target_tags==[10], "strict-interior label drift")
    need(canonical['permutation'][5]==14, "frozen expected label in drift control")
    need(square_margins([(*drift_source,F(1),F(0))],S)[0]>=0
         and square_margins([(*drift_target,F(1),F(0))],S)[0]>=0,
         "label drift preserves a real true-S square")

    # Actual label chains. Their center x-order is forced by disjoint
    # interiors of the consecutive x-coordinate ranges, including equality.
    chains=[]
    for name,ls in [('bottom',[0,4,8,12,1]),('top',[2,5,9,13,3])]:
        boxes=[clipped_box(polys[j],S) for j in ls]
        edges=[]
        for a,b in zip(boxes,boxes[1:]):
            need(a[1]<=b[0], "forced nonnegative horizontal center gap")
            max_dx=b[1]-a[0]
            max_abs_dy=max(abs(b[3]-a[2]),abs(a[3]-b[2]))
            # If a signed actual separating unit normal had nx<=1/20,
            # its center projection would be <1. Every square support
            # radius in a unit direction is >=1/2.
            need(max_abs_dy<1, "negative horizontal normal impossible")
            slack=1-max_dx/F(20)-max_abs_dy
            need(slack>0, "normal nx <= 1/20 impossible")
            edges.append({'max_dx':str(max_dx),'max_abs_dy':str(max_abs_dy),
                          'strict_slack_at_nx_one_twentieth':str(slack)})
        chains.append({'name':name,'labels':ls,
                       'square_indices':[labels.index(j) for j in ls],
                       'true_S_center_boxes':[[str(v) for v in b] for b in boxes],
                       'actual_axis_requirement':'every signed separating unit normal has nx > 1/20',
                       'edge_certificates':edges})
    # Direct subset checks extend these two-chain constraints to each of
    # the four unswapped frozen masks. Swapped masks use the true-S-safe
    # diagonal swap. No reflection about L is used to transfer a theorem.
    for z in images:
        occupied=set(z['square_ordered_labels'])
        if z['swap']:
            occupied={swap_perm[j] for j in occupied}
        need(set([0,4,8,12,1,2,5,9,13,3]) <= occupied,
             "direct full-chain coverage of image")

    h2=1-((S-1)/4)**2
    h0=F(197,500)  # 0.394
    need(h2==F(24904792191,160000000000), "strip exact radicand")
    need(h2>h0*h0, "strict rational strip endpoint")
    high=F(1,2)+h0
    need(high==F(447,500), "bottom rational height")
    # This is the squared form of 4*sqrt(1-h0^2)>S-1.
    strict_chain_gap=16*(1-h0*h0)-(S-1)**2
    need(strict_chain_gap>0, "thin-strip strict contradiction")

    # A full 17-center incircle-relaxation control, simultaneously in all
    # assigned closed polygons, with true-S walls and all 136 disk pairs.
    # First three centers are deliberately far from the local reference.
    circles=[]
    for p in poses:
        q=[]
        for value in p[:2]:
            rounded=F(round(value*10**6),10**6)
            q.append(min(S-F(1,2),max(F(1,2),rounded)))
        circles.append(tuple(q))
    circles[0]=(F(7,10),F(7,10))
    circles[1]=(F(17,10),F(1,2))
    circles[2]=(F(1,2),F(17,10))
    need(all(contains(polys[j],p) for j,p in zip(labels,circles)), "relaxed cell membership")
    circle_walls=[min(x-F(1,2),S-F(1,2)-x,y-F(1,2),S-F(1,2)-y) for x,y in circles]
    distances=[((i,j),(p[0]-q[0])**2+(p[1]-q[1])**2-1)
               for (i,p),(j,q) in combinations(enumerate(circles),2)]
    need(min(circle_walls)>=0 and min(g for ij,g in distances)>=0, "full incircle relaxation")
    failed=abs(circles[0][0]-poses[0][0])-F(1,100)
    need(failed>0, "first failed local-center inequality")
    # Nondegenerate product of 17 closed boxes. Every point choice in this
    # product satisfies all necessary incircle/wall/cell conditions.
    eps=F(1,100000)
    robust=[tuple(min(S-F(501,1000),max(F(501,1000),v)) for v in p)
            for p in circles]
    robust[6]=(robust[6][0],F(751,500))
    survivor_boxes=[(x-eps,x+eps,y-eps,y+eps) for x,y in robust]
    for label,(l,r,d,u) in zip(labels,survivor_boxes):
        need(all(contains(polys[label],p) for p in product((l,r),(d,u))),
             "entire survivor box lies in exact closed polygon")
    box_wall=min(min(l-F(1,2),S-F(1,2)-r,d-F(1,2),S-F(1,2)-u)
                 for l,r,d,u in survivor_boxes)
    box_pair_gaps=[]
    for a,b in combinations(survivor_boxes,2):
        dx=max(F(0),b[0]-a[1],a[0]-b[1])
        dy=max(F(0),b[2]-a[3],a[2]-b[3])
        box_pair_gaps.append(dx*dx+dy*dy-1)
    need(box_wall>0 and min(box_pair_gaps)>0, "whole nondegenerate box survives incircle relaxation")
    radial_slacks=[]
    for chain in chains:
        ids=chain['square_indices']
        for i,j in zip(ids,ids[1:]):
            a,b=survivor_boxes[i],survivor_boxes[j]
            dx_min=b[0]-a[1]; dx_max=b[1]-a[0]
            dy_max=max(abs(b[3]-a[2]),abs(a[3]-b[2]))
            slack=400*dx_min**2-dx_max**2-dy_max**2
            need(dx_min>0 and slack>0, "radial relaxed separator has nx > 1/20")
            radial_slacks.append(slack)
    box_local_excess=survivor_boxes[0][0]-poses[0][0]-F(1,100)
    need(box_local_excess>0, "whole surviving box violates first local-center inequality")
    # A separate real three-square control for the same failed implication.
    tri=[(*p,F(1),F(0)) for p in circles[:3]]
    tw,tp=square_margins(tri,S)
    need(tw>=0 and tp>=0, "real three-square subpacking control")
    # Endpoint pair (square3,label2)->(square9,label5): real unit squares,
    # exact horizontal separation, not the asserted nominal u=(s,-c) axis.
    end=[(F(1,2),S-F(1,2),F(1),F(0)),
         (F(3,2),S-F(1,2),F(1),F(0))]
    need(contains(polys[2],end[0][:2]) and contains(polys[5],end[1][:2]), "endpoint pair labels")
    ew,ep=square_margins(end,S)
    need(ew>=0 and ep==0, "real endpoint pair touching control")

    result={'result':'PASS','scope':'full-cell necessary constraints and rigorous thin-strip subbranch exclusions; zero complete occupancy classes excluded',
            'S':str(S),'L':str(L),'U':str(U),'L_minus_S':str(delta),
            'U_minus_S':str(U-S),'actual_square_labels':labels,'actual_mask':mask(labels),
            'canonical_mask':canonical['mask'],'canonical_square_labels':canonical['square_ordered_labels'],
            'images':images,'true_S_frame_safe_mask_pairs':[list(p) for p in frame_safe_pairs],
            'strict_interior_label_drift_control':{
              'true_S_map':'(S-y,S-x)','source':[str(v) for v in drift_source],
              'target':[str(v) for v in drift_target],'source_unique_label':5,
              'frozen_expected_label':14,'actual_target_unique_label':10,
              'unit_square_direction':['1','0'],'real_one_square_at_S':'PASS'},
            'real_U_control':{'wall_margin':str(wall),'pair_margin':str(pair),
             'wall_margin_if_reused_at_S':str(s_wall),'all_eight_true_U_images':'PASS'},
            'chains':chains,'chain_coverage_all_eight_images':'direct chain-subset checks plus only the true-S-safe diagonal swap',
            'strip_constraint':{'vertical_range_squared_lower_bound':str(h2),
             'exact_vertical_range':'sqrt(24904792191)/400000','bottom_max_y_lower_bound':'1/2+sqrt(24904792191)/400000',
             'top_min_y_upper_bound':'S-1/2-sqrt(24904792191)/400000',
             'rational_bottom_max_y_strictly_greater':str(high),
             'rational_top_min_y_strictly_less':str(S-high),
             'strict_squared_chain_gap_at_height_197_over_500':str(strict_chain_gap)},
            'incircle_relaxation_witness':{'status':'RELAXATION ONLY, not a verified square packing',
             'centers':[[str(v) for v in p] for p in circles], 'assigned_labels':labels,
             'minimum_wall_gap':str(min(circle_walls)),
             'minimum_squared_pair_gap':str(min(g for ij,g in distances)),
             'tangent_disk_pairs':[list(ij) for ij,g in distances if g==0],
             'first_failed_local_inequality':'abs(x_0-reference_x_0)<=1/100',
             'strict_excess_over_local_bound':str(failed)},
            'nondegenerate_incircle_surviving_box':{
              'status':'RELAXATION ONLY; every center choice satisfies circle, wall and cell constraints; square SAT not certified',
              'boxes_in_square_order':[[str(v) for v in b] for b in survivor_boxes],
              'box_convention':['xmin','xmax','ymin','ymax'],
              'uniform_half_width':str(eps),'minimum_wall_margin':str(box_wall),
              'minimum_squared_pair_gap':str(min(box_pair_gaps)),
              'all_eight_adjacent_chain_radial_relaxed_normals_have_nx_greater_than_one_twentieth':True,
              'minimum_radial_squared_comparison_slack':str(min(radial_slacks)),
              'first_failed_local_inequality':'abs(x_0-reference_x_0)<=1/100',
              'minimum_excess_over_local_bound':str(box_local_excess)},
            'three_square_true_S_control':{'poses':[[str(v) for v in p] for p in tri],
             'labels':labels[:3],'wall_margin':str(tw),'pair_margin':str(tp)},
            'endpoint_pair_true_S_control':{'poses':[[str(v) for v in p] for p in end],
             'assigned_labels':[2,5],'wall_margin':str(ew),'pair_margin':str(ep),
             'possible_signed_axis':['1','0'],'nominal_u_axis_from_chosen_horizontal_v':['0','-1']},
            'coverage':'thin-bottom and thin-top closed subbranches excluded; their open complements retained; no local-box or common-direction bridge established'}
    (HERE/'geometry_certificate.json').write_text(json.dumps(result,indent=2)+'\n')
    print('PASS exact label map: 3439615 -> 1900015 by antidiagonal at L')
    print('PASS actual square labels:',labels)
    print('PASS canonical ordered labels:',canonical['square_ordered_labels'])
    print('PASS true-S frame-safe mask pair: 3439615, 3727103')
    print('PASS four frame-safe mask pairs:',frame_safe_pairs)
    print('PASS strict-interior label drift under true-S antidiagonal: 5 -> 10, not frozen 14')
    print('PASS eight genuine U packing images, strict walls and 136 strict pairs each')
    print('PASS bottom and top five-cell actual signed normals have nx > 1/20')
    print('PASS five-cell vertical range >= sqrt(24904792191)/400000')
    print('PASS closed thin-strip exclusions at 447/500 and S-447/500')
    print('PASS full 17-center incircle relaxation outside local .01 boxes; NOT real squares')
    print('PASS full product of 17 nondegenerate closed boxes survives incircle relaxation')
    print('PASS exact true-S three-square and endpoint-pair controls')
    print('COMPLETE OCCUPANCY CLASSES EXCLUDED: 0')


if __name__=='__main__':
    main()
