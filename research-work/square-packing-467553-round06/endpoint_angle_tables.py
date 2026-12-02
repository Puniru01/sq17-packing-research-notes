"""Generate only the nonnegative integer coefficient tables used by Lean.

UpperCornerAngles.lean independently checks the two polynomial identities
against these data using the ring tactic, for arbitrary real variables.
"""

from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path

from corner_bernstein import controls


def table(which, name, side, t0, bmid, gap, reserve):
    t1 = F("0.415")
    n,m = (6,2) if which == 1 else (4,4)
    b0,b1 = (bmid,F(1)) if which == 1 else (F(0),bmid)
    cols = []
    for j in range(m+1):
        b = b0+(b1-b0)*F(j,m)
        D,E,V = 1-b*b,2*b,1+b*b
        d,e = D/V,E/V
        data = []
        for i in range(n+1):
            t = t0+(t1-t0)*F(i,n)
            C,U,H = 1-t*t,2*t,1+t*t
            c,s = C/H,U/H
            x = F(1,2)+(2+c*s+3*s-s*side)/c
            y = F(3,2)+(2+3*c-c*side)/s
            if which == 1:
                res = d*(side-F(3,2)-x)+e*(side-F(3,2)-y)-1
                den = V*C*H*U
            else:
                res = ((c*d-s*e)*(d*(side-1)-e*(y+F(1,2))-1)
                       +(c*e+s*d)*((d+e)*(side-1)-1)-(2+c+2*s))
                den = H*V**2*U
            data.append((-res-gap)*den-reserve)
        cols.append(controls(data))
    grid = [controls([col[i] for col in cols]) for i in range(n+1)]
    width = (t1-t0)**n*(b1-b0)**m
    vals = [[c*comb(n,i)*comb(m,j)/width for j,c in enumerate(row)] for i,row in enumerate(grid)]
    den = lcm(*(value.denominator for row in vals for value in row))
    assert all(value>0 for row in vals for value in row)
    ints = [[int(value*den) for value in row] for row in vals]
    assert all(F(v,den)==q for row1,row2 in zip(ints,vals) for v,q in zip(row1,row2))
    rows = ",\n    ".join("["+", ".join(str(v) for v in row)+"]" for row in ints)
    return (f"def scale{name} : ℕ := {den}\n\n"
            f"def weights{name} : List (List ℕ) :=\n  [ {rows} ]\n")


if __name__ == "__main__":
    data = ("import Mathlib.Data.Nat.Basic\n\n"
            "/-! Integer Bernstein data for UpperCornerAngles. -/\n"
            "namespace UpperCornerAngleData\n\n")
    for suffix, params in [("", ("4.67553","0.3620439","0.3309487","1e-7","1e-12")),
                           ("Sharp", ("4.67553009360","0.36204389331432338",
                                      "0.33094867472273991","1e-12","1e-13")),
                           ("Ultra", ("4.675530093604550951633","0.36204389331432338345",
                                      "0.33094867472273991043","1e-22","1e-26"))]:
        for case, label in [(1,"A"),(2,"B")]:
            data += table(case, label+suffix, *map(F,params))+"\n"
    data += "end UpperCornerAngleData\n"
    Path(__file__).with_name("UpperCornerAngleData.lean").write_text(data, encoding="utf-8")
