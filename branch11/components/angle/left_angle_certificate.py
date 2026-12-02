#!/usr/bin/env python3
"""Exact whole-(1,1) necessary left-angle constraint.

Proves a CLOSED near-horizontal subbranch impossible, not the full branch.
All fractions and the 256-corner minimization are exact. The accompanying
proof justifies the continuous support and layer-cake reductions.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import time
try:
    import resource
except ImportError:
    resource=None


def need(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, required=True,
                        help='unchanged geometry_input.json from the critical baseline')
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('LEFT_ANGLE_CERTIFICATE.json'))
    parser.add_argument('--replay', type=Path)
    args = parser.parse_args()
    started=time.perf_counter()
    raw=args.input.read_bytes(); data=json.loads(raw)
    S=F(data['S']); a=F(447,500); q=F(23,200)
    ids=(0,2,8,3); labels=tuple(data['actual_square_labels'][i] for i in ids)
    need(S==F(467553,100000) and labels==(0,6,14,2),'wrong frozen branch geometry')
    cells=[[[F(z) for z in p] for p in data['cells'][label]] for label in labels]
    boxes=[]
    for cell in cells:
        xx=[p[0] for p in cell]; yy=[p[1] for p in cell]
        box=(min(xx),max(xx),min(yy),max(yy))
        need(set(map(tuple,cell))==set(product(box[:2],box[2:])), 'not a closed rectangle')
        boxes.append(box)
    need([b[:2] for b in boxes]==[(F('.5'),F('1.29')),(F('.5'),F('1.411')),
                                  (F('.5'),F('1.411')),(F('.5'),F('1.29'))], 'x ranges changed')
    need(all(boxes[i][3]<=boxes[i+1][2] for i in range(3)), 'left chain y order absent')
    B=max(b[1] for b in boxes); M=B-F(1,2); H=S-2*a
    kappa=(1-q*q-q)/2
    need(0<q and q*q<F(1,2) and kappa>0, 'invalid support angle range')

    # Every actual separating axis has total half-width at least1.
    # For a horizontal-like source axis n=(c,+/-s), a true left wall and
    # x<=B strengthen this to s*dy>=1+c(c+s)/2-cB. Therefore, using
    # c>=1-q^2 and c<=1, dy>=h. This is valid for every 0<s<=q.
    # The s=0 case is impossible since 3/2-B>0.
    horizontal_gap=(F(3,2)-B)/q-q/2+(1-q*q)/2
    ordinary_gap=1-q*M
    need(F(3,2)-B>0 and ordinary_gap>0, 'horizontal/negative-vertical case gap')
    need(horizontal_gap>ordinary_gap, 'horizontal transfer not stronger')
    horizontal_chain=horizontal_gap+2*ordinary_gap
    need(horizontal_chain>H,'a horizontal separator is not globally excluded')

    # With all separators vertical-up, the proof gives dy >=1+
    # kappa*|s_i-s_j|+min(s_i*dx,s_j*dx). The common actual s_i is
    # shared by both incident pairs. Layer-cake reduces s_i to +/-q;
    # concavity in x then reduces all center x coordinates to endpoints.
    records=[]; best=None; best_row=None
    for xx in product(*(b[:2] for b in boxes)):
        for signs in product((-1,1),repeat=4):
            cost=sum(min(F(signs[i])*(xx[i+1]-xx[i]), F(signs[i+1])*(xx[i+1]-xx[i]))
                     +kappa*abs(signs[i+1]-signs[i]) for i in range(3))
            row={'x':[str(x) for x in xx],'sin_signs':list(signs),'scaled_cost':str(cost)}
            records.append(row)
            if best is None or cost<best:
                best,best_row=cost,row
    need(len(records)==256,'missing vertex combination')
    need(best==2*kappa-2*M,'exact corner minimum changed')
    vertical_chain=3+q*best
    need(vertical_chain>H,'vertical shared-angle chain does not contradict')

    # Exact true four-square control with a rational common direction.
    # It is NOT a17-square packing. It demonstrates that the left subset
    # remains feasible when larger rotations are admitted.
    th=F(2,25); c=(1-th*th)/(1+th*th); s=2*th/(1+th*th)
    m=(c+s)/2; eps=F(1,10000)
    x0=x8=m+eps; x2=F('1.4109'); x3=F('1.2899'); y0=F('.895')
    y2=y0+(1-s*(x2-x0))/c+eps
    y8=y2+(1-c*(x2-x8))/s+eps
    y3=y8+(1-s*(x3-x8))/c+eps
    centers=[(x0,y0),(x2,y2),(x8,y8),(x3,y3)]
    need(c*c+s*s==1 and s>q, 'true control direction')
    need(y0>a and y3<S-a, 'control not in strict branch')
    walls=[]
    for (x,y),box in zip(centers,boxes):
        need(box[0]<=x<=box[1] and box[2]<=y<=box[3], 'control outside assigned cell')
        margins=(x-m,y-m,S-x-m,S-y-m)
        need(min(margins)>0, 'control violates a true wall')
        walls.extend(margins)
    pairs=[]
    for i in range(4):
        for j in range(i+1,4):
            dx=centers[j][0]-centers[i][0];dy=centers[j][1]-centers[i][1]
            # All four squares have actual a=(c,-s), a_perp=(s,c).
            gap=max(abs(c*dx-s*dy),abs(s*dx+c*dy))-1
            need(gap>0,'control square interiors overlap')
            pairs.append({'squares':[ids[i],ids[j]],'strict_SAT_gap':str(gap)})

    # Independent provenance check of the branch index of the old U witness.
    ref=[[F(z) for z in row] for row in data['poses']]
    bottom=(0,1,12,5,4); top=(3,9,14,15,7)
    branch=(next(j for j,i in enumerate(bottom,1) if ref[i][1]>a),
            next(j for j,i in enumerate(top,1) if ref[i][1]<S-a))
    need(branch==(3,2), 'reference U branch index changed')
    body={
        'schema':'SQ17-LAST11-LEFT-ANGLE-v1', 'status':'PASS',
        'scope':'closed near-axis subbranch excluded; entire(1,1) branch NOT excluded',
        'S':str(S),'branch_closed_bounds':{'y0_min':str(a),'y3_max':str(S-a)},
        'actual_square_indices':list(ids),'cell_labels':list(labels),
        'definition_of_phi':'closest-horizontal directed edge with positive cosine; phi in[-pi/4,pi/4), choosing -pi/4 at the equal-distance tie',
        'excluded_closed_angle_condition':'all four abs(sin(phi_i))<=q',
        'q':str(q),'support_kappa':str(kappa),
        'B':str(B),'maximum_center_horizontal_difference':str(M),'branch_span_cap':str(H),
        'horizontal_case':{'individual_vertical_gap':str(horizontal_gap),
                           'every_pair_vertical_gap':str(ordinary_gap),
                           'chain_span_lower':str(horizontal_chain),
                           'strict_contradiction_gap':str(horizontal_chain-H)},
        'vertical_case':{'corner_count':len(records),'minimum_scaled_cost':str(best),
                         'minimizer':best_row,'chain_span_lower':str(vertical_chain),
                         'strict_contradiction_gap':str(vertical_chain-H),'all_corners':records},
        'full_branch_necessary_conclusion':'there exists i in{0,2,8,3} with abs(sin(phi_i))>23/200',
        'remaining_disjoint_branches':[
            {'first_above_cut_square':i,'all_prior_left_squares_at_most_q':list(ids[:j]),
             'sign':sign,'status':'OPEN; no full branch exclusion'}
            for j,i in enumerate(ids) for sign in ('sin(phi_i)>q','sin(phi_i)<-q')],
        'four_square_true_control':{
            'scope':'actual four-square subpacking only; not17-square counterexample',
            'square_indices':list(ids),'directions':[[str(c),str(-s)]]*4,
            'centers':[[str(x),str(y)] for x,y in centers],
            'strict_branch_slacks':[str(y0-a),str(S-a-y3)],
            'minimum_wall_gap':str(min(walls)),'pair_records':pairs,
            'minimum_pair_gap':str(min(F(row['strict_SAT_gap']) for row in pairs)),
            'all_absolute_sines':str(s),'greater_than_q':True},
        'reference_U_branch_at_S_cutoffs':list(branch),
        'whole_11_branch_excluded':False,'whole_occupancy_classes_removed':0,'lean_run':False,
        'input_geometry_sha256':hashlib.sha256(raw).hexdigest()
    }
    serialized=json.dumps(body,indent=2,ensure_ascii=False)+'\n'
    if args.replay:
        need(args.replay.read_text()==serialized,'saved certificate differs')
        print('REPLAY PASS',args.replay)
    else:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(serialized)
        print('WROTE',args.output)
    print('q',q,'kappa',kappa,'corner count',len(records))
    print('Horizontal chain lower',horizontal_chain,'gap',horizontal_chain-H)
    print('Vertical chain lower',vertical_chain,'gap',vertical_chain-H)
    print('True FOUR-square control: minimum wall',min(walls),'minimum pair',min(F(row['strict_SAT_gap']) for row in pairs))
    print('WHOLE(1,1) BRANCH EXCLUDED: NO; whole-class count gain:0; Lean not run')
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss if resource else None
    print('Seconds:',time.perf_counter()-started,'max_rss_KiB:',peak)


if __name__=='__main__':main()
