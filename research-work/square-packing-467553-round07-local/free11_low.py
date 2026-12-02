"""Low-angle exclusion with only squares 9 and 13 near one direction."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent /
                       "square-packing-467553-round06"))
from corner_modes import NOISE, RHO, TMIN, check, direction, intervals, poses
from free_corner_neighbors import FROZEN, GRID, STEPS, mask_at, rat_dir, target


def angular_screen(ref):
    def d(i,j):
        raw = tuple((ref[j][k]-ref[i][k])*GRID for k in (0,1))
        check(all(z.denominator==1 for z in raw),"reference off the integer grid")
        xy = tuple(map(int,raw))
        check(abs(xy[0])+abs(xy[1])<=2*GRID, "rounding budget for an edge")
        return xy

    def white_masks(i,j,blue):
        mask=0
        xy=d(i,j)
        for w in STEPS:
            dirs=(blue,w) if i in (9,13) else (w,blue)
            mask|=mask_at(i,j,dirs,*xy)
        return mask

    angles = [rat_dir((lo+hi)/2) for lo,hi in intervals(TMIN)]
    other=[]
    for i,j,k in ((2,8,9),(1,12,13)):
        xy=d(i,j)
        possible=[a for a in angles if any(mask_at(i,j,(w,a),*xy) for w in STEPS)]
        other.append((j,k,possible,d(j,k)))

    endpoint_pairs=((3,9),(13,6),(9,14),(13,16))
    result=[]
    d1,d2=d(9,11),d(11,13)
    for lo,hi in intervals(TMIN):
        if lo>=TMIN:
            break
        a=rat_dir((lo+hi)/2)
        m=[white_masks(i,j,a) for i,j in endpoint_pairs]
        if not all(m):
            continue
        if not all(any(mask_at(j,k,(b,a),*xy) for b in pool)
                   for j,k,pool,xy in other):
            continue
        if not any(mask_at(9,11,(a,b),*d1) and mask_at(11,13,(b,a),*d2)
                   for b in angles):
            continue
        result.append((lo,hi,*m[:2]))
    check(bool(result),"unexpected empty hull")
    records={(m1,m2) for _,_,m1,m2 in result}
    print("low cells",len(result),"hull",result[0][0],result[-1][1],"end masks",records,
          flush=True)
    check(records=={(target("u",3,9),target("u",13,6))},
          "a competing endpoint owner survives joint low-angle screening")
    return result[0][0],result[-1][1]


def middle_transfers(ref, lower, upper):
    cmin,smax=direction(upper)
    cmax,smin=direction(lower)
    cs=(cmin-NOISE,cmax+NOISE)
    sn=(smin-NOISE,smax+NOISE)
    check(min(cs+sn)>0,"quadrant for an actual end-square direction")

    # In (u',v') coordinates, where the directed u' comes from either
    # anchored square, each internal edge has axial projection U and
    # transverse projection f. Test both competing transverse normals.
    for i,j,d0,gain,change in ((9,11,F(1,12),F(1,10),F('1.49')),
                                (11,13,F(1,25),F(1,4),F('1.47'))):
        x=ref[j][0]-ref[i][0]
        y=ref[j][1]-ref[i][1]
        xx=(x-2*RHO,x+2*RHO)
        yy=(y-2*RHO,y+2*RHO)
        us=[s*dx-c*dy for c,s,dx,dy in product(cs,sn,xx,yy)]
        fs=[c*dx+s*dy for c,s,dx,dy in product(cs,sn,xx,yy)]
        umax,umin=max(us),min(us)
        fmax=max(map(abs,fs))
        co,si=direction(d0)
        dsq=max(map(abs,xx))**2+max(map(abs,yy))**2
        check(dsq<((1+co+si)/2)**2,"distance does not bound the relative angle")
        check(fmax+si*umax<1 and co*umin-si*fmax>0,"a competing signed axis survives")
        check(min((1-d0)/2,F(1,2)-fmax)>gain,"insufficient width gain")
        check(max(map(abs,xx))+max(map(abs,yy))<change,"direction conversion loss")
        print("edge",i,j,"|tan(delta/2)| <",d0,"gain >",gain,
              "times |sin(delta)|, change <",change,"times eta")


def low_contradiction(ref,lower,upper):
    check(ref[4][0]==ref[6][0], "reference coordinates of the right stack")
    for i in (0,1,2,3,4,6,14,16):
        x,y=ref[i][:2]
        check(min(x,y,FROZEN-x,FROZEN-y)<=F('0.500001'),"white wall angular bound")
    # The upper bound for the low-chain terminal support in round 06 is
    # valid throughout [0.31,0.41]; its numerical constants are checked
    # here for this interval as well.
    check(F('.31')<=lower<=upper==TMIN<=F('.41'),"wall support range")
    c,_=direction(upper)
    _,s=direction(lower)
    check(F('.494')*s+F('.46')*c-(F('.011')*F('1.5')+F('.27'))/2>0,
          "terminal support compensation")
    c,s=direction(TMIN)
    low_gap=3+c+2*(s+c)-(s+c)*FROZEN
    # The numerator of this positive gap decreases up to TMIN and its
    # denominator 1+t^2 increases.
    check(4-2*FROZEN+2*FROZEN*TMIN < 0, "small-angle derivative")
    loss=(2*F('4.04')+F('1.49')+F('1.47'))*NOISE
    check(low_gap>F(120,10**9)>loss, "four-edge error budget")
    print("four-edge loss bound",loss,"endpoint gap strictly above",F(120,10**9))


def main():
    ref=poses()
    lower,upper=angular_screen(ref)
    # This isolated internal-transfer lemma also covers high angles up to
    # 0.41; the endpoint and frozen-side results below only concern t<=TMIN.
    middle_transfers(ref,lower,F('.41'))
    low_contradiction(ref,lower,upper)


if __name__=="__main__":
    main()
