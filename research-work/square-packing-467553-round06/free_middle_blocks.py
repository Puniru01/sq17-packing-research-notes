"""Interval and support checks for free rotations of squares 10 and 12.

The required near-common directions are those of 8, 9, 11 and 13. Square
10 is tested between 2 and 11; square 12 is tested between 1 and 13.
Both may rotate independently through their whole range.
"""

from fractions import Fraction as F
from itertools import product
from corner_modes import NOISE, RHO, TMIN, check, direction, intervals, poses
from free_corner_neighbors import GRID, STEPS, check_axes, mask_at, rat_dir


def main():
    ref = poses()
    centers = [(int(x*GRID),int(y*GRID)) for x,y,_,_ in ref]
    def delta(i,j):
        a,b = centers[i]
        u,v = centers[j]
        check(abs(u-a)+abs(v-b)<=2*GRID, "reference interval bound")
        return u-a,v-b

    chains = ((2,10,11),(1,12,13))
    # Only a necessary angular marginal is used for the two freed squares.
    # In each cell first test the free square against the white neighbor,
    # then test the same free angle against its blue neighbor.
    all_angles = [rat_dir((a+b)/2) for a,b in intervals(TMIN)]
    feasible = {}
    for i,j,k in chains:
        xy = delta(i,j)
        ok = [angle for angle in all_angles
              if any(mask_at(i,j,(white,angle),*xy) for white in STEPS)]
        feasible[i,j,k] = (ok,delta(j,k))
    def joint_angle(_lower,_upper,blue):
        for (_,j,k),(options,xy) in feasible.items():
            if not any(mask_at(j,k,(mid,blue),*xy) for mid in options):
                return False
        return True
    _, top = check_axes(all_white=True, detached=(10,12), blue_test=joint_angle)
    check(top<=F('.41'), "angle hull too wide")

    # The true direction of the blue square at the end of a two-edge chain
    # is within NOISE of the common one. Sine and cosine are monotone on
    # the half-angle interval under consideration.
    c0,s0 = direction(TMIN)
    c1,s1 = direction(top)
    cs = (c1-NOISE,c0+NOISE)
    sn = (s0-NOISE,s1+NOISE)
    check(F('0.70')<cs[0] and cs[1]<F('0.77') and F('0.63')<sn[0] and sn[1]<F('0.71'),
          "anchor direction range")
    check(TMIN>F(1,3) and top<F(1,2) and F(7,5)-2*NOISE>F('1.39'), "near-diagonal support")
    # For the freely rotating white neighbor, the walls give
    # |tan(phi/2)| < .011. Throughout the angular range |cos-sin| < .14.
    gamma = (F('.14')+F('1.5')*F('.022'))/2
    d0 = F(1,20)
    cos0,sin0 = direction(d0)
    h0 = cos0+sin0
    # 2 sin(|delta-phi|/2) <= 2*.05+2*.011. In l1 the induced
    # change of directional components is at most sqrt(2) times that.
    decr = F(283,200)*2*(d0+F('.011'))
    white_axis_cost = (1+F('1.39')-decr)/2
    def bounds(i,j):
        dx = ref[j][0]-ref[i][0]
        dy = ref[j][1]-ref[i][1]
        xx,yy = (dx-2*RHO,dx+2*RHO),(dy-2*RHO,dy+2*RHO)
        uv = [c*x+s*y for c,s,x,y in product(cs,sn,xx,yy)]
        fv = [-s*x+c*y for c,s,x,y in product(cs,sn,xx,yy)]
        return xx,yy,min(uv),max(uv),max(map(abs,fv))
    for i,j,k in chains:
        x,y,vmin,vmax,f1 = bounds(i,j)
        x2,y2,v2min,v2max,f2 = bounds(j,k)
        _,_,_,_,fsum = bounds(i,k)
        check(min(x+y+x2+y2)>0, "unexpected displacement sign")
        check(max(abs(z) for z in x2)**2+max(abs(z) for z in y2)**2 < ((1+h0)/2)**2,
              "the free angle is not forced by distance")
        check(max(x[1]+F('.022')*y[1],y[1]+F('.022')*x[1])<white_axis_cost,
              "competing white normal")
        for lo,hi,f in ((vmin,vmax,f1),(v2min,v2max,f2)):
            check(f+sin0*hi<1 and cos0*lo-sin0*f>0, "competing signed transverse normal")
        check(f2<1, "competing end-square transverse normal")
        # If both edges use the middle-square normal, their transverse
        # center offsets telescope. If the second uses the end-square
        # normal, the positive width increment only pays the first offset.
        spare = min(F(1,2)-gamma-fsum,cos0*(1-d0)/2-gamma-f1)
        claimed = F(5761 if j == 10 else 12571,100000)
        check(spare>claimed, "two-edge width gain smaller than the reported bound")
        mx = abs(ref[k][0]-ref[i][0])+abs(ref[k][1]-ref[i][1])+4*RHO
        cap = F(513 if j == 10 else 518,100)
        check(mx+2<cap<2*F('4.04'), "projection change exceeds the reported or old budget")
        print(f"{i}->{j}->{k}: net coefficient > {int(spare*100000)}/100000",
              f"; conversion cost < {int((mx+2)*100+1)}/100 times eta")
    print("Both middle rotations are free; common-direction assumption uses 8, 9, 11, 13 only.")


if __name__=="__main__":
    main()
