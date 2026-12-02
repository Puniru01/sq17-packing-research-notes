"""Reconstruct an exact nonnegative combination of wall and separation inequalities.

The floating point tableau selects a candidate basis only. Exact rational
elimination and a separate coefficient check decide every reported bound.
"""

from fractions import Fraction as F
from itertools import combinations
from near_endpoint import FROZEN, UPPER, T, direction, poses, radius


NVAR = 35  # x0,y0,...,x16,y16,L


def rows_for(config):
    rows = []
    cutoff = F(1, 10**12)
    for i, (x, y, a, b) in enumerate(config):
        half = (abs(a)+abs(b))/2
        for k, value in enumerate((x, UPPER-x, y, UPPER-y)):
            if value-half > cutoff:
                continue
            v = [0] * NVAR
            v[2*i+k//2] = (-1 if k%2 else 1)
            v[-1] = k%2
            rows.append((("W",i,k), v, half))
    for i,j in combinations(range(17), 2):
        x,y,a,b = config[i]
        u,v,c,d = config[j]
        axes = [(a,b),(-b,a),(c,d),(-d,c)]
        options = []
        for axis,(n,m) in enumerate(axes):
            dot = (u-x)*n+(v-y)*m
            sign = 1 if dot >= 0 else -1
            rhs = radius(a,b,n,m)+radius(c,d,n,m)
            options.append((abs(dot)-rhs, axis, sign, n*sign, m*sign, rhs))
        gap,axis,sign,n,m,rhs = max(options, key=lambda op:op[0])
        if gap > cutoff:
            continue
        row = [0]*NVAR
        row[2*i:2*i+2] = [-n,-m]
        row[2*j:2*j+2] = [n,m]
        rows.append((("P",i,j,axis,sign), row, rhs))
    return rows


def candidate_basis(cols):
    # Phase I simplex with artificial columns and Bland's rule for ties.
    m, n = NVAR, len(cols)
    table = [[float(c[i]) for c in cols]+[float(i == j) for j in range(m)]
             +[float(i == m-1)] for i in range(m)]
    reduced = [sum(t[j] for t in table) for j in range(n)]+[0.0]*m
    basis = list(range(n,n+m))
    eps = 1e-8
    for _ in range(12000):
        enter = next((j for j,v in enumerate(reduced) if v>eps and j not in basis), None)
        if enter is None:
            return basis
        choices = [(max(0,t[-1])/t[enter],basis[i],i)
                   for i,t in enumerate(table) if t[enter] > eps]
        ratio = min(v for v,_,_ in choices)
        _,leave = min((b,i) for v,b,i in choices if v <= ratio+1e-10)
        pivot = table[leave][enter]
        p = [v/pivot for v in table[leave]]
        table[leave] = p
        for i,row in enumerate(table):
            if i != leave:
                k = row[enter]
                table[i] = [a-k*b for a,b in zip(row,p)]
        k = reduced[enter]
        reduced = [a-k*b for a,b in zip(reduced,p)]
        basis[leave] = enter
    raise ArithmeticError("floating basis search exceeded its budget")


def exact_weights(cols, basis):
    m,n = NVAR,len(cols)
    aug = [[F(cols[j][i] if j<n else int(i==j-n)) for j in basis]+[F(i==m-1)]
           for i in range(m)]
    for j in range(m):
        i = next(i for i in range(j,m) if aug[i][j])
        aug[i],aug[j] = aug[j],aug[i]
        pivot = aug[j][j]
        aug[j] = [x/pivot for x in aug[j]]
        for row in range(m):
            if row != j and aug[row][j]:
                k = aug[row][j]
                aug[row] = [a-k*b for a,b in zip(aug[row],aug[j])]
    w = [F(0)]*n
    for i,j in enumerate(basis):
        value = aug[i][-1]
        if value < 0 or (j >= n and value):
            raise ValueError("invalid basis for a nonnegative certificate")
        if j<n:
            w[j] = value
    for k in range(m):
        if sum(a*c[k] for a,c in zip(w,cols)) != int(k==m-1):
            raise ValueError("linear coefficient mismatch")
    return w


def neighborhood(config):
    # u is the directed normal along four consecutive separating lines. The
    # fifth separation is vertical. Numbering here is 0-based as in Lean.
    c,s = direction(T)
    chain = [(3,9), (9,11), (11,13), (13,6)]
    vertical = (4,6)
    wrong_margins = []
    for i,j in [*chain, vertical]:
        reference = (F(0),F(1)) if (i,j)==vertical else (s,-c)
        x,y,a,b = config[i]
        u,v,d,e = config[j]
        matches = []
        for n,m in ((a,b),(-b,a),(d,e),(-e,d)):
            for sign in (1,-1):
                z,w = sign*n,sign*m
                g = (u-x)*z+(v-y)*w-radius(a,b,z,w)-radius(d,e,z,w)
                if (z,w)==reference:
                    matches.append(g)
                else:
                    wrong_margins.append(g)
        if not matches or min(matches) <= 0:
            raise ValueError("reference chain ordering or normal is incorrect")
    rho,eta = F(1,100),F(1,10**9)
    if max(wrong_margins) >= -F(1,20) or 4*rho+18*eta >= F(1,20):
        raise ValueError("a competing separating axis is not excluded")
    tmax = F("0.3620439")
    # f(t) = (6+4t)-S(1+2t-t²) is decreasing on [0,tmax].
    # The deficit in the chain inequality equals f(t)/(1+t²).
    f = 6+4*tmax-FROZEN*(1+2*tmax-tmax*tmax)
    deficit = f/(1+tmax*tmax)
    if not (0<T<=tmax and 4-2*FROZEN+2*FROZEN*tmax < 0 and deficit > 70*eta):
        raise ValueError("chain inequality does not contradict the frozen side")
    print("five ordered separating pairs =", [*chain, vertical])
    print("largest wrong-normal signed gap < -1/20:", max(wrong_margins) < -F(1,20))
    print("pose neighborhoods: center coordinate radius =",rho,"direction component radius =",eta)
    print("for all 0 <= t <=",tmax,", chain deficit exceeds",int(deficit*10**10),"/ 1e10")
    print("maximum allowed loss in that deficit =",70*eta)


def main():
    config = poses()
    rows = rows_for(config)
    cols = [r[1] for r in rows]
    w = exact_weights(cols, candidate_basis(cols))
    lower = sum(a*r[2] for a,r in zip(w,rows))
    penalty = sum(a*(1 if r[0][0]=="W" else 18) for a,r in zip(w,rows))
    eta = F(1,10**10)
    if lower-penalty*eta <= FROZEN:
        raise ValueError("certificate does not reach the frozen target")
    print("candidate rows =",len(rows),"positive weights =",sum(a>0 for a in w))
    print("active wall rows, active pair rows =",[sum(a>0 and r[0][0]==k for a,r in zip(w,rows))
                                                   for k in ("W","P")])
    print("fixed-orientation lower bound (rounded down as units of 1e-15) =",int(lower*10**15))
    print("perturbation penalty <", int(penalty)+1, "for componentwise eta =", eta)
    print("perturbed lower bound (rounded down as units of 1e-12) =", int((lower-penalty*eta)*10**12))
    print("rows with positive multipliers =", [r[0] for a,r in zip(w,rows) if a])
    neighborhood(config)


if __name__ == "__main__":
    main()
