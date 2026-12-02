"""Control tables for the monotone interpolation in UpperCornerExact.lean."""

from fractions import Fraction as F
from math import lcm
from pathlib import Path
from endpoint_exact_mode import numerators
from corner_bernstein import controls


def eval_poly(p, t, b):
    return sum(q*t**i*b**j for (i,j),q in p.terms.items())


def boards(index):
    n,m = (6,2) if index == 0 else (4,4)
    b0,b1 = (F('.3309'),F(1)) if index == 0 else (F('.331'),F(0))
    boards = []
    for L in (F('4.67553'),F('4.67554')):
        p = -numerators(L)[index]
        columns = [controls([eval_poly(p,F('.362')+F('.053')*F(i,n),b0+(b1-b0)*F(j,m))
                             for i in range(n+1)]) for j in range(m+1)]
        boards.append([controls([col[i] for col in columns]) for i in range(n+1)])
    den = lcm(*(v.denominator for board in boards for row in board for v in row))
    label = ('A','B')[index]
    result = f'def scale{label} : ℕ := {den}\n\n'
    for kind,board in zip(('Lo','Hi'),boards):
        rows=[]
        for row in board:
            ints=[int(v*den) for v in row]
            assert all(F(i,den)==v for i,v in zip(ints,row))
            rows.append('['+', '.join(map(str,ints))+']')
        result += f'def tab{label}{kind} : List (List ℤ) :=\n  ['+',\n   '.join(rows)+']\n\n'
    return result


if __name__ == '__main__':
    file = Path(__file__).with_name('UpperCornerExactData.lean')
    file.write_text('import Mathlib.Data.Int.Basic\n\nnamespace UpperCornerExactData\n\n'
                    + boards(0)+boards(1)+'end UpperCornerExactData\n',encoding='utf8')
