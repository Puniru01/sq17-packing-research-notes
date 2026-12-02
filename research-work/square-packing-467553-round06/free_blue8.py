"""Free the rotation of 8 as well as 10, 12 and all white squares.

The angular exclusion is simultaneous.  Each independent square is tested
against both of its neighbors using the same angular interval.  All later
numerical comparisons use exact fractions.
"""

from fractions import Fraction as F
from itertools import product

from corner_modes import NOISE, RHO, TMIN, check, direction, intervals, poses
from free_corner_neighbors import FROZEN, GRID, STEPS, check_axes, mask_at, rat_dir


def angular_hull(ref):
    centers = [(int(x*GRID), int(y*GRID)) for x, y, _, _ in ref]

    def delta(i, j):
        dx = centers[j][0]-centers[i][0]
        dy = centers[j][1]-centers[i][1]
        check(abs(dx)+abs(dy) <= 2*GRID, "exterior rounding estimate")
        return dx, dy

    angles = [rat_dir((a+b)/2) for a, b in intervals(TMIN)]
    viable = []
    for i, j, k in ((2,8,9), (2,10,11), (1,12,13)):
        first = delta(i,j)
        possible = [a for a in angles if any(
            mask_at(i,j,(white,a),*first) for white in STEPS)]
        viable.append((j,k,possible,delta(j,k)))

    def chains_hold(_lo, _hi, blue):
        return all(any(mask_at(j,k,(a,blue),*d)
                       for a in possible) for j,k,possible,d in viable)

    return check_axes(all_white=True, detached=(8,10,12), blue_test=chains_hold)


def check_transfers(ref, top):
    c0, s0 = direction(TMIN)
    c1, s1 = direction(top)
    # The numerator of the small-angle obstruction decreases up to TMIN;
    # its positive denominator increases. Test its worst endpoint exactly.
    gap = 3+c0+2*(s0+c0)-(s0+c0)*FROZEN
    check(4-2*FROZEN+2*FROZEN*TMIN < 0, "small-angle slope bound")
    check(gap > F(120,10**9) > 4*F('4.04')*NOISE, "small-angle clearance exhausted")
    cs, sn = (c1-NOISE, c0+NOISE), (s0-NOISE, s1+NOISE)
    check(F('.70') < cs[0] and cs[1] < F('.77')
          and F('.63') < sn[0] and sn[1] < F('.71'), "anchor range")
    check(TMIN > F(1,3) and top < F(1,2) and F(7,5)-2*NOISE > F('1.39'),
          "anchor lower bound")
    check(max(abs(c-s) for c,s in product(cs,sn)) < F('.14'), "anchor spread")
    hmax = F('1.5')

    def bounds(i,j):
        dx, dy = (ref[j][k]-ref[i][k] for k in (0,1))
        xx, yy = (dx-2*RHO,dx+2*RHO), (dy-2*RHO,dy+2*RHO)
        uv = [c*x+s*y for c,s,x,y in product(cs,sn,xx,yy)]
        fv = [-s*x+c*y for c,s,x,y in product(cs,sn,xx,yy)]
        return xx, yy, min(uv), max(uv), max(map(abs,fv))

    d0 = F(1,30)
    cos0, sin0 = direction(d0)
    x, y, umin, umax, f1 = bounds(2,8)
    x2, y2, u2min, u2max, f2 = bounds(8,9)
    check(min(x+y+x2+y2)>0, "sign of center coordinates")
    check(x2[1]**2+y2[1]**2 < ((1+cos0+sin0)/2)**2, "distance fails to cap angle")

    # A normal of square 8 against square 2 costs at least this much.
    white_cost = (1+F('1.39')-F(283,200)*2*(d0+F('.011')))/2
    check(max(umax+sin0*f1, f1+sin0*umax)<white_cost, "a normal of 8 might separate 2/8")
    check(x[1]+F('.022')*y[1]<1 and y[0]-F('.022')*x[1]>0,
          "a competing signed white normal on 2/8")
    check(x[1]<F('.225'), "first horizontal offset")
    check(F('.14')+hmax*sin0<F('.24'), "free square difference of components")
    check(F('.225')+(F('.24')+F('.011')*hmax)/2 < F('.46'),
          "lower wall gain of 2 cannot pay the transfer")

    check(f2 < F('.10') and f2+sin0*u2max < 1
          and cos0*u2min-sin0*f2>0, "wrong 8/9 normal")
    gain = min((1-d0)/2, F(1,2)-F('.10'))
    wall_loss = hmax/2*(hmax*d0+F('.14'))
    check(gain-wall_loss>F(1,4), "insufficient gain for square 8")

    # Re-center at the derivative of 2s+H^2/2 before converting from the
    # actual angle of square 9 to the common angle.  Both H bounds hold for
    # the actual and for the nominal directions.
    hh=(F('1.39'),hmax)
    dx9=max(abs(ref[9][0]+e-h) for e,h in product((-RHO,RHO),hh))
    dy9=max(abs(ref[9][1]+e-2-h) for e,h in product((-RHO,RHO),hh))
    check(dx9+dy9<F(1,4), "common-angle conversion budget")
    print("8->9 surplus exceeds one quarter times |sin(delta)|")
    print("conversion of the square-9 lower bound costs less than eta/4")


if __name__ == "__main__":
    reference = poses()
    _, top = angular_hull(reference)
    check(top<=F('.41'), "old transfers for the two other free squares")
    check_transfers(reference,top)
