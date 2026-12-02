"""Exact two-parameter sign certificates for the upper-right corner.

The input rows encode all closed configurations in the specified separating
mode, without any equality or choice of centers. Bernstein controls are
computed over the full parameter boxes, not checked just at sample poses.
"""

from fractions import Fraction as F
from math import comb


L = F(467553, 100000)
TMIN = F(3620439, 10000000)
MAX = F(415, 1000)
BMID = F(3309487, 10000000)
GAP = F(1, 10**7)


def cleared(which, t, b):
    T, C, S = 1+t*t, 1-t*t, 2*t
    J, D, E = 1+b*b, 1-b*b, 2*b
    if which == 1:
        numer = (D*((L-2)*C*T - 2*T*T-C*S-(3-L)*S*T)*S
                 + E*((L-3)*S-2*T-(3-L)*C)*C*T - J*C*T*S)
        denom = J*C*T*S
    else:
        numer = ((C*D-S*E)*((D*(L-1)-2*E-J)*S-E*(2*T+(3-L)*C))
                 + (C*E+S*D)*((D+E)*(L-1)-J)*S - (2*T+C+2*S)*J*J*S)
        denom = T*J*J*S
    return numer, denom


def residuals(t, b):
    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    d, e = (1-b*b)/(1+b*b), 2*b/(1+b*b)
    k, ell = c*d-s*e, c*e+s*d
    x = F(1,2)+(2+c*s+3*s-L*s)/c
    y = F(3,2)+(2+3*c-L*c)/s
    w = F(3,2)+c+2*s
    a = d*(x+F(1,2))-e*(L-1)+F(1,2)
    cap = d*(L-1)-e*(y+F(1,2))-F(1,2)
    top = (d+e)*(L-1)-F(1,2)
    return cap-a, k*cap+ell*top-w-(1+k+ell)/2


def controls(values):
    """Solve for univariate Bernstein controls from equally spaced exact samples."""
    n = len(values)-1
    table = []
    for k,val in enumerate(values):
        x = F(k,n)
        table.append([comb(n,i)*x**i*(1-x)**(n-i) for i in range(n+1)]+[val])
    for i in range(n+1):
        p = next(k for k in range(i,n+1) if table[k][i])
        table[i],table[p] = table[p],table[i]
        pivot=table[i][i]
        table[i]=[w/pivot for w in table[i]]
        for k in range(n+1):
            if k != i:
                mult = table[k][i]
                table[k] = [x-mult*y for x,y in zip(table[k],table[i])]
    return [row[-1] for row in table]


def certificate(which):
    n,m = (6,2) if which == 1 else (4,4)
    # Any red square has a representative direction in the fourth quadrant,
    # so its half-angle parameter ranges from 0 to 1. The first geometric
    # residual does not use the signs of k and ell.
    b0,b1 = (BMID,F(1)) if which == 1 else (F(0),BMID)
    cols=[]
    for j in range(m+1):
        b=b0+(b1-b0)*F(j,m)
        values=[]
        for i in range(n+1):
            t=TMIN+(MAX-TMIN)*F(i,n)
            num,den=cleared(which,t,b)
            if den<=0 or residuals(t,b)[which-1]*den != num:
                raise ValueError("cleared numerator mismatch")
            values.append(-num-GAP*den)
        cols.append(controls(values))
    rows=[controls([col[i] for col in cols]) for i in range(n+1)]
    if min(min(row) for row in rows)<=0:
        raise ValueError("strict positivity certificate failed")
    # A second grid verifies the expansion, including each degree bound.
    for i in range(n+2):
        for j in range(m+2):
            u,v=F(i,n+1),F(j,m+1)
            t,b=TMIN+(MAX-TMIN)*u,b0+(b1-b0)*v
            num,den=cleared(which,t,b)
            expansion=sum(rows[k][l]*comb(n,k)*u**k*(1-u)**(n-k)
                          *comb(m,l)*v**l*(1-v)**(m-l)
                          for k in range(n+1) for l in range(m+1))
            if expansion != -num-GAP*den:
                raise ValueError("Bernstein identity failed")
    return b0,b1,rows


def main():
    for which in (1,2):
        b0,b1,rows=certificate(which)
        smallest=min(min(row) for row in rows)
        print("inequality",which,"t in",(TMIN,MAX),"b in",(b0,b1))
        print("bidegree", (len(rows)-1,len(rows[0])-1),
              "positive controls",len(rows)*len(rows[0]),
              "minimum >", int(smallest * 10**12),"/10^12")
    print("In each case the corresponding geometric residual is strictly below -1/10^7.")


if __name__=="__main__":
    main()
