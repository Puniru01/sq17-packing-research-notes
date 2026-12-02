#!/usr/bin/env python3
"""Exact geometry bridge for square 11 with no near-parallel hypothesis.

Conditional on the stated 0.01 center boxes, actual S walls, the screened
common-angle range, and only squares 9/13 being eta-close to that direction.
The certificate records rational inequalities, not a full-cell exclusion.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import sys


def need(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--research', type=Path, required=True,
                    help='directory containing frozen round05 and round06 folders')
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    research = args.research.resolve()
    sys.path.insert(0, str(research/'square-packing-467553-round06'))
    from free_corner_neighbors import mask_at, rat_dir, STEPS, GRID
    from corner_modes import intervals, BMID, TMIN
    from near_endpoint import poses, direction, FROZEN, UPPER, verify
    ref=poses(); rho=F(1,100); eta=F(13,10**10)
    margins={}
    def positive(name, value):
        need(value>0, name+' is not strict')
        margins[name]=str(value)
        return value
    def direction_bounds(lo, hi):
        cmin,smax=direction(hi); cmax,smin=direction(lo)
        return (cmin,cmax),(smin,smax)
    def bounds(i,j,cs,sn):
        dx,dy=(ref[j][a]-ref[i][a] for a in (0,1))
        xx,yy=(dx-2*rho,dx+2*rho),(dy-2*rho,dy+2*rho)
        uv=[c*x+s*y for c,s,x,y in product(cs,sn,xx,yy)]
        fv=[-s*x+c*y for c,s,x,y in product(cs,sn,xx,yy)]
        return xx,yy,min(uv),max(uv),max(map(abs,fv))

    # The walls, not an orientation assumption, force the white angles.
    wall_labels=(0,1,2,3,4,6,7,14,16)
    for i in wall_labels:
        x,y=ref[i][:2]
        need(min(x,y,FROZEN-x,FROZEN-y)<=F('0.500001'), 'missing white wall')
    hcap=2*(F('0.500001')+rho)
    csine=(hcap*hcap-1)/2
    need(csine/F('.7')<F('.029') and 1-F('.029')**2>F('.999')**2
         and csine/F('.999')<F('.021') and F('.021')/F('1.999')<F('.011'),
         'white angle bootstrap')
    relative_cos=F('.999')**2-F('.021')**2
    need(F('.042')/(1+relative_cos)<F('.03'), 'relative white angle')
    stack=[]
    for i,j,axis in ((0,1,0),(0,2,1),(4,6,1)):
        transverse=1-axis
        need(ref[i][transverse]==ref[j][transverse], 'reference stack misalignment')
        longitudinal=ref[j][axis]-ref[i][axis]
        wrong=2*rho+F('.022')*(longitudinal+2*rho)
        positive(f'stack_{i}_{j}_wrong_normal',1-wrong)
        positive(f'stack_{i}_{j}_positive_sign',
                 F('.999')*(longitudinal-2*rho)-F('.021')*2*rho)
        stack.append([i,j,axis])
    positive('stack_gain',min(F('.494'),F('.485'))-F('.021')-F('.46'))

    # A true pair 11/13 bounds their relative square angle by distance.
    d13=F(1,25); cc,ss=direction(d13)
    dx,dy=(ref[13][a]-ref[11][a] for a in (0,1))
    distance2=(abs(dx)+2*rho)**2+(abs(dy)+2*rho)**2
    positive('distance_11_13',((1+cc+ss)/2)**2-distance2)
    c0,s0=direction(TMIN); c1,s1=direction(F(163,400))
    r13lo=(s0-eta)/(1+c0+eta)
    r13hi=(s1+eta)/(1+c1-eta)
    r11lo=(r13lo-d13)/(1+r13lo*d13)
    r11hi=(r13hi+d13)/(1-r13hi*d13)
    positive('own11_lower_halfangle',r11lo-F('.316'))
    positive('own11_upper_halfangle',F('.456')-r11hi)
    broad=(F('.316'),F('.456'))

    # Geometric two-step derivation in the ACTUAL direction w of square11.
    d0=F(1,20); co,si=direction(d0); tanmax=si/co
    cs,sn=direction_bounds(*broad)
    x,y,u1lo,u1hi,f1=bounds(2,10,cs,sn)
    x2,y2,u2lo,u2hi,f2=bounds(10,11,cs,sn)
    positive('distance_10_11',((1+co+si)/2)**2-max(map(abs,x2))**2-max(map(abs,y2))**2)
    positive('anchor_hmin',min(sum(direction(z)) for z in broad)-F('1.39'))
    white_cost=(1+F('1.39')-F(283,200)*2*(d0+F('.011')))/2
    positive('competing_white_axis',white_cost-max(x[1]+F('.022')*y[1],y[1]+F('.022')*x[1]))
    for tag,lo,hi,f in (('2_10',u1lo,u1hi,f1),('10_11',u2lo,u2hi,f2)):
        positive(tag+'_transverse',1-f-si*hi)
        positive(tag+'_signed_longitudinal',co*lo-si*f)
    positive('own11_transverse',1-f2)
    # Every chosen direction and its expression in the white frame stay in
    # the same quadrant, so the signed support expansion is exact.
    nmin=min(cs[0]*co-sn[1]*si,sn[0]*co-cs[1]*si)
    positive('middle_direction_components',nmin)
    positive('middle_in_white_frame',F('.999')*nmin-F('.021'))
    spread=max(abs(c-s) for c,s in product(cs,sn))
    positive('white2_wall_compensation',
             F('.494')*cs[0]+F('.46')*sn[0]-(spread+F('.011')*F('1.5'))/2)
    # The lower-chain terminal compensation is needed also above TMIN.
    positive('lower_chain_terminal_compensation',
             F('.494')*F('.55')+F('.46')*F('.70')-(F('.27')+F('.011')*F('1.5'))/2)

    def two_step_data(lo,hi):
        cs,sn=direction_bounds(lo,hi)
        gamma=(max(abs(c-s) for c,s in product(cs,sn))+F('.033'))/2
        *_,f1=bounds(2,10,cs,sn)
        *_,fsum=bounds(2,11,cs,sn)
        coefficient=min(F(1,2)-gamma-fsum,co*(1-d0)/2-gamma-f1)
        loss=tanmax*max(F(0),-coefficient)
        # Both coefficients of c and s in this expression are negative.
        need(ref[11][0]+rho>1 and ref[11][1]+rho>2, 'wrong pressure signs')
        pressure=F(3,2)+cs[1]*(1-ref[11][0]-rho)+sn[1]*(2-ref[11][1]-rho)-loss
        return coefficient,loss,pressure

    # The generalized two-step bound permits a negative surplus but caps
    # its loss; this excludes the entire broad-angle upper tail.
    tail=[]
    for k in range(410,456):
        lo,hi=F(k,1000),F(k+1,1000)
        coefficient,loss,pressure=two_step_data(lo,hi)
        need(pressure>F(7,1000),'upper-tail pressure contradiction not proved')
        tail.append({'interval':[str(lo),str(hi)],'two_step_coefficient':str(coefficient),
                     'max_loss':str(loss),'strict_pressure_gap':str(pressure)})
    core_spare,_,_=two_step_data(F('.316'),F('.41'))
    positive('own11_exact_pressure_surplus',core_spare)
    need(core_spare>F(6,10000),'exact-pressure reserve too small')

    # A direct signed-axis audit for ACTUAL square11 angle, with no relation
    # to the common angle used when selecting its cell. Red/white states
    # are unions of all wall-compatible white-angle intervals.
    red=[]
    for lo,hi in intervals(BMID):
        if hi>BMID: continue
        p=rat_dir((lo+hi)/2,-1); masks=[]
        for i,j in ((14,15),(15,16),(15,7)):
            xy=tuple(int((ref[j][a]-ref[i][a])*GRID) for a in (0,1))
            need(sum(map(abs,xy))<=2*GRID,'signed-axis rounding budget')
            m=0
            for white in STEPS:
                m |= mask_at(i,j,(p,white) if i==15 else (white,p),*xy)
            masks.append(m)
        if all(masks):
            need(masks[1]==2 and masks[2]==8,'red corner owner changed')
            red.append((lo,hi,p))
    need(len(red)==201 and red[0][0]>=F('.22') and red[-1][1]<=BMID,'red cover mismatch')
    # The support inequalities are multiplied by the ACTUAL nonnegative
    # coordinates of w in the red orthonormal basis (p,q).  Neither of
    # these checks replaces w by the common direction of squares9/13.
    awmin,hwmax=direction(F('.41'))
    awmax,hwmin=direction(F('.316'))
    dmin,emax=direction(BMID)
    dmax,emin=direction(red[0][0])
    positive('own11_red_k_lower',awmin*dmin-hwmax*emax)
    positive('own11_red_m_lower',awmin*emin+hwmin*dmin)
    # k=w dot p is at most1 by Cauchy since both are unit vectors.
    xy=tuple(int((ref[15][a]-ref[11][a])*GRID) for a in (0,1))
    need(sum(map(abs,xy))<=2*GRID,'mixed-axis rounding budget')
    mixed=[]; empty=0
    for lo,hi in intervals(F('.316')):
        if lo<F('.316') or hi>F('.41'): continue
        w=rat_dir((lo+hi)/2)
        row=[]
        for lb,ub,p in red:
            m=mask_at(11,15,(w,p),*xy)
            need(m in (0,2),'a competing11->15 signed axis survives')
            row.append(m)
            empty += not m
        mixed.append({'interval':[str(lo),str(hi)],'masks':row})
    need(len(mixed)==188 and empty==17682,'mixed-angle cover changed')
    # These are necessary interval tests. TOL retains equality and bounds
    # all independent center and angular perturbations, per frozen proof.
    gamma=F(1,2000)+eta
    need(2*F(283,200)*rho+10*gamma<F(17,500),'interval outward budget')

    # Clean high residual error: only the two-anchor13 chain is converted.
    eps=F('4.04')*eta
    route13=F('5.18')*eta+eps
    high_loss=route13/F('.6')
    low_loss=F('11.74')*eta
    scalar_gap=F(1,10**7)
    need(high_loss==F(461,30)*eta,'high residual error algebra')
    positive('final_scalar_contradiction',scalar_gap-high_loss-low_loss/20)
    wall,pair=verify(ref)
    out={'schema':'SQ17-CRITICAL-OWN11-GEOMETRY-v1','status':'PASS',
         'scope':'0.01 center branch; only9/13 eta-near one unit direction; no11 nearparallel assumption',
         'side':str(FROZEN),'rho':str(rho),'eta':str(eta),
         'common_high_t':[str(TMIN),'163/400'],
         'derived_own11_prebox':[str(r11lo),str(r11hi)],
         'derived_own11_final_halfangle':['79/250','41/100'],
         'all_own11_upper_tail_closed':tail,'strict_margins':margins,
         'white_stack_pairs':stack,
         'low_red_intervals':[[str(lo),str(hi)] for lo,hi,p in red],
         'own11_mixed_axis_cover':mixed,
         'mixed_pair_count':len(red)*len(mixed),'empty_pairs':empty,'surviving_axis_mask':2,
         'high_residual_loss':str(high_loss),'low_chain_loss':str(low_loss),
         'final_scalar_gap':str(scalar_gap-high_loss-low_loss/20),
         'U_control':{'side':str(UPPER),'minimum_wall_margin':str(wall),'minimum_pair_margin':str(pair)},
         'whole_occupancy_orbits_removed':0,'lean_run':False}
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    print('PASS own11 geometry; broad half-angle .316..456; upper tail .41..456 excluded in46 closed intervals')
    print('Minimum upper-tail pressure gap:',min(F(row['strict_pressure_gap']) for row in tail))
    print('Own11 pressure surplus:',core_spare)
    print('Actual11/red pairs:',len(red)*len(mixed),'empty:',empty,'all other masks: own11 positive only')
    print('High residual loss:',high_loss,'final coupled strict gap:',scalar_gap-high_loss-low_loss/20)
    print('U control: PASS; whole occupancy count gain:0; Lean not run')


if __name__=='__main__':main()
