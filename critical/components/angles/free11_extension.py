"""Exact arithmetic extension of the supplied FREE11_LOW conditional result.

Only squares 9 and 13 have the near-common-direction hypothesis.  Square
11 is arbitrary.  All center-box assumptions are hypotheses, not deductions
from a 24-cell occupancy label.  This file does not invoke Lean.

The implementation retains closed parameter cells and directed separating
axes, including the axis owner.  It produces a replayable list of surviving
angle cells and an exact Bernstein certificate for the high-red branch.
"""

from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import argparse
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "input" / "research-work"
sys.path.insert(0, str(SOURCE / "square-packing-467553-round06"))
sys.path.insert(0, str(SOURCE / "square-packing-467553-round07-local"))

from corner_modes import (DIVISIONS, GAMMA, NOISE, RHO, TOL, check,
                          direction, intervals, poses)
from free_corner_neighbors import GRID, STEPS, mask_at, rat_dir, target
from free11_low import middle_transfers
from free_blue8 import check_transfers as blue8_transfers
from near_endpoint import FROZEN, UPPER, T, BETA, verify
import corner_bernstein as bern

OLD_T = F(3620439, 10**7)
NEW_T = F(36204396, 10**8)
OLD_B = F(3309487, 10**7)
NEW_B = F(3309466, 10**7)
GAP = F(1, 10**7)
WALLS = (0, 1, 2, 3, 4, 6, 7, 14, 16)


def cells(*cuts):
    grid = sorted({F(k, DIVISIONS) for k in range(DIVISIONS + 1)} | set(cuts))
    return list(zip(grid, grid[1:]))


def wall_checks(ref):
    """Wall-induced independent white angles; no near-axis hypothesis."""
    for i in WALLS:
        x, y = ref[i][:2]
        check(min(x, y, FROZEN-x, FROZEN-y) <= F('0.500001'),
              f"wall reference for {i}")
    for i, j, k in ((0,1,1), (0,2,0), (4,6,0)):
        check(ref[i][k] == ref[j][k], f"reference stack {i},{j}")
    hmax = 2 * (F('0.500001') + RHO)
    csprod = (hmax*hmax - 1)/2
    check(csprod/F('.7') < F('.029'), "initial white sine bound")
    check(1-F('.029')**2 > F('.999')**2, "white cosine bound")
    check(csprod/F('.999') < F('.021'), "white sine bound")
    check(F(21,1999) < F('.011'), "white half-angle bound")
    relcos = F('.999')**2 - F('.021')**2
    check(F('.042')/(1+relcos) < F('.03'), "relative white half-angle")
    check(min(F('.494'),F('.485'))-F('.021') > F('.46'),
          "wall stack gain")
    check(F(283,200)**2 > 2 and 2*F(283,200)*RHO + 10*GAMMA < TOL,
          "closed-cell directed support error")
    check(all(hi-lo <= F(1,DIVISIONS)
              for lo,hi in cells(OLD_T,NEW_T)+cells(OLD_B,NEW_B)),
          "all cell widths bounded")


def screen(ref):
    def delta(i,j):
        v = [(ref[j][k]-ref[i][k])*GRID for k in (0,1)]
        check(all(z.denominator == 1 for z in v), "reference integer scale")
        xy = tuple(int(z) for z in v)
        check(abs(xy[0])+abs(xy[1]) <= 2*GRID, "reference edge l1 bound")
        return xy

    for i,j,label in ((0,1,'x'),(0,2,'y'),(4,6,'y')):
        xy = delta(i,j)
        m = 0
        for a,b in product(STEPS,repeat=2):
            m |= mask_at(i,j,(a,b),*xy)
        check(m and (m & ~target(label,i,j)) == 0,
              f"white stack signed axes {i},{j}")

    angles = [rat_dir((lo+hi)/2) for lo,hi in cells(OLD_T)]
    chains = []
    for i,j,k in ((2,8,9),(1,12,13)):
        xy = delta(i,j)
        first = [a for a in angles if any(mask_at(i,j,(w,a),*xy) for w in STEPS)]
        chains.append((i,j,k,first,delta(j,k)))
        print('first-leg free angle cells',i,j,len(first),flush=True)

    def white_mask(i,j,a):
        xy = delta(i,j)
        result = 0
        for w in STEPS:
            dirs = (a,w) if i in (9,13) else (w,a)
            result |= mask_at(i,j,dirs,*xy)
        return result

    pairs = ((3,9,'u'),(13,6,'u'),(9,14,'v'),(13,16,'v'))
    d1,d2 = delta(9,11),delta(11,13)
    blue = []
    for lo,hi in cells(OLD_T,NEW_T):
        a = rat_dir((lo+hi)/2)
        m = [white_mask(i,j,a) for i,j,_ in pairs]
        if not all(m):
            continue
        if not all(any(mask_at(j,k,(b,a),*xy) for b in first)
                   for i,j,k,first,xy in chains):
            continue
        free11 = [index for index,b in enumerate(angles)
                  if mask_at(9,11,(a,b),*d1) and mask_at(11,13,(b,a),*d2)]
        if not free11:
            continue
        wanted = [target(label,i,j) for i,j,label in pairs]
        if hi <= F('.41'):
            check(m == wanted, f"endpoint axes or owner in selected branch at {lo}")
        blue.append({'lo':str(lo),'hi':str(hi),'endpoint_masks':m,
                     'free11_cells':free11})
    check(blue, "no surviving blue cells")
    selected = [r for r in blue if F(r['hi']) <= F('.41')]
    check(all(F(r['lo'])>=F('.41') or F(r['hi'])<=F('.41') for r in blue),
          "selected branch cut coverage")
    exceptional = [r for r in blue if F(r['lo']) >= F('.41')]
    exceptional_proof = exceptional_axis(ref,exceptional)
    lower,upper = F(selected[0]['lo']),F(selected[-1]['hi'])
    check(F('.31') <= lower <= upper <= F('.41'), "selected joint blue envelope")
    low = [r for r in selected if F(r['hi']) <= NEW_T]
    high = [r for r in selected if F(r['lo']) >= NEW_T]
    check(len(low)+len(high) == len(selected), "blue split coverage")
    print('blue cells',len(blue),'full hull',blue[0]['lo'],blue[-1]['hi'],
          'selected hull',lower,upper,
          'low',len(low),'high',len(high),flush=True)
    print('exceptional t>.41 cells rigorously eliminated',len(exceptional),flush=True)
    print('all endpoint signed masks',[target(l,i,j) for i,j,l in pairs],flush=True)

    redpairs = ((14,15,2),(15,16,0),(15,7,1))
    red = []
    for lo,hi in cells(OLD_B,NEW_B):
        p = rat_dir((lo+hi)/2,-1)
        masks = []
        for i,j,_ in redpairs:
            xy = delta(i,j)
            m = 0
            for w in STEPS:
                m |= mask_at(i,j,(p,w) if i==15 else (w,p),*xy)
            masks.append(m)
        if not all(masks):
            continue
        if lo >= NEW_B:
            for k in (0,1):
                check(masks[k] == 1 << (2*redpairs[k][2]+1),
                      f"high-red required owner {lo}, pair {k}")
        if hi <= OLD_B:
            for k in (1,2):
                check(masks[k] == 1 << (2*redpairs[k][2]+1),
                      f"low-red required owner {lo}, pair {k}")
        red.append({'lo':str(lo),'hi':str(hi),'masks':masks})
    check(red, "no surviving red cells")
    check(all(F('.22') <= F(r['lo']) <= F(r['hi']) <= F('.52') for r in red),
          "red support envelope")
    print('red cells',len(red),'hull',red[0]['lo'],red[-1]['hi'],
          'high-red',sum(F(r['lo'])>=NEW_B for r in red),flush=True)
    return selected,red,lower,upper,exceptional_proof


def exceptional_axis(ref,records):
    """Use the actual square-16 axis to remove the two coarse-grid artifacts.

    In both records the only surviving signed axis for 13->16 is the
    positive first axis of 16 (mask 32).  The wall bounds its sine, while
    the separation inequality uses its actual direction and support.
    """
    check(len(records)==2,"unexpected number of exceptional blue cells")
    lo=min(F(r['lo']) for r in records)
    hi=max(F(r['hi']) for r in records)
    check((lo,hi)==(F(551,1000),F(69,125)),"exceptional angle hull")
    check(all(r['endpoint_masks'][3]==32 for r in records),
          "exceptional 13->16 owner must be square 16's positive first axis")
    cmin,smax=direction(hi)
    cmax,smin=direction(lo)
    cs,sn=(cmin-NOISE,cmax+NOISE),(smin-NOISE,smax+NOISE)
    dx=ref[16][0]-ref[13][0]
    dy=ref[16][1]-ref[13][1]
    xx,yy=(dx-2*RHO,dx+2*RHO),(dy-2*RHO,dy+2*RHO)
    check(cs[0]*F('.999')-sn[1]*F('.021')>0
          and sn[0]*F('.999')-cs[1]*F('.021')>0,
          "signs in actual square-16 support")
    axial=[x-(c+s)/2 for c,s,x in product(cs,sn,xx)]
    transverse=[y-(s-c)/2 for c,s,y in product(cs,sn,yy)]
    check(min(axial)>0,"positive axial coefficient")
    cap=max(axial)+F('.021')*max(map(abs,transverse))
    check(cap<F('.489')<F(1,2),"actual square-16 separating axis impossible")
    print('exceptional t in',lo,hi,'actual-axis LHS <',cap,
          '< 489/1000 < 1/2',flush=True)
    return {'coarse_cells':records,'t_interval':[str(lo),str(hi)],
            'required_signed_axis_mask':32,'axial_upper':str(max(axial)),
            'transverse_absolute_upper':str(max(map(abs,transverse))),
            'lhs_upper':str(cap),'separation_required_lower':'1/2',
            'white_sine_strict_upper':'21/1000'}


def transfer12(ref, top):
    """Recheck only 1->12->13; square 11 is not used as an anchor."""
    c0,s0 = direction(OLD_T)
    c1,s1 = direction(top)
    cs,sn = (c1-NOISE,c0+NOISE),(s0-NOISE,s1+NOISE)
    check(F('.70')<cs[0] and cs[1]<F('.77')
          and F('.63')<sn[0] and sn[1]<F('.71'), "13 anchor range")
    check(OLD_T>F(1,3) and top<F(1,2) and F(7,5)-2*NOISE>F('1.39'),
          "13 anchor l1 lower bound")
    check(max(abs(c-s) for c,s in product(cs,sn))<F('.14'), "anchor spread")
    gamma = (F('.14')+F('1.5')*F('.022'))/2
    d0=F(1,20)
    co,si=direction(d0)
    cost=(1+F('1.39')-F(283,200)*2*(d0+F('.011')))/2
    def bounds(i,j):
        dx,dy=(ref[j][k]-ref[i][k] for k in (0,1))
        xx,yy=(dx-2*RHO,dx+2*RHO),(dy-2*RHO,dy+2*RHO)
        uv=[c*x+s*y for c,s,x,y in product(cs,sn,xx,yy)]
        fv=[-s*x+c*y for c,s,x,y in product(cs,sn,xx,yy)]
        return xx,yy,min(uv),max(uv),max(map(abs,fv))
    x,y,u0,u1,f1=bounds(1,12)
    x2,y2,v0,v1,f2=bounds(12,13)
    *_,fsum=bounds(1,13)
    check(min(x+y+x2+y2)>0,"positive center displacements")
    check(max(map(abs,x2))**2+max(map(abs,y2))**2<((1+co+si)/2)**2,
          "12 relative angle cap")
    check(max(x[1]+F('.022')*y[1],y[1]+F('.022')*x[1])<cost,
          "12 first leg forbids white normals")
    for lo,hi,f in ((u0,u1,f1),(v0,v1,f2)):
        check(f+si*hi<1 and co*lo-si*f>0,"12 signed transverse normals")
    check(f2<1,"13 transverse normal")
    spare=min(F(1,2)-gamma-fsum,co*(1-d0)/2-gamma-f1)
    check(spare>F(12571,100000),"12 telescoping gain")
    displacement=sum(abs(ref[13][k]-ref[1][k]) for k in (0,1))+4*RHO
    check(displacement+2<F('5.18')<2*F('4.04'),"12 common-angle loss")
    print('1->12->13 gain > 12571/100000; conversion < 5.18 eta',flush=True)
    return spare


def sign_certificate():
    """F1 < -1e-7 on [OLD_T,.415] x [NEW_B,1]."""
    old=bern.BMID
    bern.BMID=NEW_B
    b0,b1,rows=bern.certificate(1)
    bern.BMID=old
    minimum=min(map(min,rows))
    check(minimum>0,"strict F1 sign")
    # Independent evaluations against the direct geometric residual.
    for t,b in ((OLD_T,NEW_B),(NEW_T,NEW_B),(F('.415'),F(1)),(T,BETA)):
        n,d=bern.cleared(1,t,b)
        check(bern.residuals(t,b)[0]*d==n,"direct F1 identity")
    print('F1 exact Bernstein controls',len(rows)*len(rows[0]),
          'minimum',minimum,'float',float(minimum),flush=True)
    return {'t_interval':[str(OLD_T),str(bern.MAX)],
            'b_interval':[str(b0),str(b1)],'gap':str(GAP),
            'bidegree':[6,2], 'positive_denominator':'(1+b^2)(1-t^2)(1+t^2)(2t)',
            'controls':[[str(x) for x in row] for row in rows],
            'minimum':str(minimum)}


def losses_and_low(ref, lower, upper):
    middle_transfers(ref,lower,F('.41'))
    blue8_transfers(ref,upper)
    spare12=transfer12(ref,upper)
    # RIGHT_CORNER's actual white supports: the coefficients below are twice
    # the support gain per |sin(phi)|.  They remain positive over our hull.
    A,B,h=F('.989'),F('.011'),F('1.5')
    gain14=(A*F('.55')-F('.27')-B*h)*F('.57')+A*F('.41')-F('.49')-B*h
    gain16=(A*F('.70')-F('.27')-B*h)*F('.41')+A*F('.57')-F('.49')-B*h
    check(gain14>F('.04') and gain16>F('.2'),"corner white support compensation")
    c,_=direction(NEW_T)
    _,s=direction(lower)
    check(F('.494')*s+F('.46')*c-(F('.011')*F('1.5')+F('.27'))/2>0,
          "low-chain terminal white support")
    def G(side,t):
        c,s=direction(t)
        return 3+c+2*(c+s)-(c+s)*side
    lowloss=F('11.04')*NOISE
    gap=G(FROZEN,NEW_T)
    check(4-2*FROZEN+2*FROZEN*NEW_T<0,"low numerator monotonicity")
    check(gap>lowloss,"new low-cutoff strict gap")
    pair=F('4.04')*NOISE
    # F1 loss: d DX+e DY+h mu+2 eps, DX<=4mu+6eps,
    # DY<=5mu+7eps, h=d+e<=3/2.  Thus <=9mu+25eps/2.
    highloss=9*NOISE+F(25,2)*pair
    check(highloss==F(1547,20_000_000_000)<GAP,"high-red error budget")
    actual_highloss=F(10,7)*(NOISE/4+pair)+F(100,63)*(F('5.18')*NOISE+pair)
    check(actual_highloss==F(170053,6_300_000_000_000)<F(3,10**8)<GAP,
          "actual-red-axis high-branch error budget")
    print('new low cutoff',NEW_T,'gap',gap,'loss',lowloss,
          'strict margin',gap-lowloss,flush=True)
    print('F1 error bound',highloss,'strictly below',GAP,flush=True)
    print('stronger actual-red-axis F1 error',actual_highloss,'< 3/100000000',flush=True)
    # The known U witness is an actual packing, independently checked.
    wall,separation=verify(ref)
    check(T<NEW_T and BETA>NEW_B,"U parameter placement")
    check(G(UPPER,T)<0 and G(UPPER,NEW_T)<0,"U does not meet S gap")
    old_side=bern.L
    bern.L=UPPER
    u_f1=bern.residuals(T,BETA)[0]
    bern.L=old_side
    check(u_f1>0,"U actual high-red residual control")
    print('U control: 68 strict walls, 136 strict pairs; U-S =',UPPER-FROZEN,
          'G_U(reference t)',G(UPPER,T),flush=True)
    return {'low_cutoff':str(NEW_T),'low_gap':str(gap),'low_loss':str(lowloss),
            'low_margin':str(gap-lowloss),'high_red_loss':str(highloss),
            'high_red_actual_axis_loss':str(actual_highloss),
            'gain14_twice':str(gain14),'gain16_twice':str(gain16),
            'transfer12_gain':str(spare12),'U':str(UPPER),'U_t':str(T),
            'U_b':str(BETA),'U_min_wall':str(wall),'U_min_pair':str(separation),
            'U_low_gap_at_reference':str(G(UPPER,T)),
            'U_low_gap_at_new_cutoff':str(G(UPPER,NEW_T)),
            'U_high_red_F1_at_reference':str(u_f1)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',default=str(HERE/'FREE11_EXTENSION_CERTIFICATE.json'))
    parser.add_argument('--replay',help='Compare recomputed exact data with this certificate')
    args=parser.parse_args()
    ref=poses()
    wall_checks(ref)
    blue,red,lower,upper,exceptional=screen(ref)
    limits=losses_and_low(ref,lower,upper)
    sign=sign_certificate()
    body={'status':'strict conditional subbranch lemma; not occupancy elimination',
          'S':str(FROZEN),'rho':str(RHO),'eta':str(NOISE),
          'reference_centers':[[str(p[0]),str(p[1])] for p in ref],
          'blue_anchor_squares':[9,13],'free_square11':True,
          'blue_cells':blue,'red_cells':red,'limits':limits,
          'exceptional_actual_axis_certificate':exceptional,
          'high_red_F1':sign,
          'complement':{'selected_t':[str(NEW_T),str(upper)],'selected_t_left_open':True,
                        'selected_b':[red[0]['lo'],str(NEW_B)],'selected_b_right_open':True}}
    text=json.dumps(body,indent=2,sort_keys=True)+'\n'
    if args.replay:
        expected=Path(args.replay).read_text()
        check(expected==text,'saved certificate differs from independent recomputation')
        print('REPLAY PASS',args.replay,flush=True)
    else:
        Path(args.output).write_text(text)
        print('WROTE',args.output,flush=True)
    print('SHA256',hashlib.sha256(text.encode()).hexdigest(),flush=True)


if __name__=='__main__':
    main()
