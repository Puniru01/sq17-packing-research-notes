"""Count 17-label supersets of the arbitrary-angle geometric exclusions."""

from itertools import combinations
from math import comb
from polygon_wall_filter import cells, symmetries


# Each triple specifies the coordinate grid step (in thousandths), number of
# orientation intervals, and occupied labels. See POLYGON_WALL_FILTER.txt.
CORES = [
    (49, 10, (4,7,8,9,10,11,12,13,16,17,18,19,21,22)),
    (49, 10, (0,4,6,8,10,12,14,16,18,19,21,22)),
    (49, 10, (0,4,6,8,10,12,14,16,17,18,19,22)),
    (38, 10, (0,4,5,6,8,9,12,16,17,18,19,20)),
    (38, 10, (6,7,9,10,11,12,13,16,17,18,19,21,22)),
    (38, 10, (1,4,6,7,8,10,11,12,16,18,19,21,22)),
    (38, 10, (1,4,6,7,8,10,12,14,16,17,18,19,22)),
]

def mask(labels):
    return sum(1<<n for n in labels)


def shadow(cores):
    group=symmetries(cells())
    roots={frozenset(g[i] for i in root) for _,_,root in cores for g in group}
    reduced=sorted((r for r in roots if not any(q<r for q in roots)),key=lambda r:tuple(sorted(r)))
    sets=set()
    for root in reduced:
        base=mask(root)
        for extra in combinations(sorted(set(range(24))-root),17-len(root)):
            sets.add(base|mask(extra))
    new={s for s in sets if (s>>16).bit_count()<=6}
    def fixed(which):
        ordered=tuple(sorted(which))
        out=[]
        for g in group:
            # Counting fixed points only needs the bits moved by a symmetry.
            shifted=[(1<<i,1<<g[i]) for i in range(24) if i!=g[i]]
            out.append(sum(all(bool(m&a)==bool(m&b) for a,b in shifted) for m in ordered))
        assert sum(out)%8==0
        return out
    fixed_all=fixed(sets);fixed_new=fixed(new)
    # Independently sweep all complementary seven-label choices. Here each
    # forbidden core must be disjoint from the unoccupied labels.
    universe=(1<<24)-1
    root_masks=[mask(r) for r in roots]
    direct=set()
    for blank in combinations(range(24),7):
        hole=mask(blank)
        if (hole>>16).bit_count()>=2 and any(not (hole&r) for r in root_masks):
            direct.add(universe^hole)
    assert direct==new
    orbits=0
    while direct:
        next_set=direct.pop()
        lab=[i for i in range(24) if next_set>>i&1]
        direct.difference_update(mask(g[i] for i in lab) for g in group)
        orbits+=1
    assert orbits==sum(fixed_new)//8
    print('Nonredundant symmetry images of forbidden cores:',len(reduced))
    print('All supersets:',len(sets),'fixed:',fixed_all,'orbits:',sum(fixed_all)//8)
    print('Additional after central rule <= 6:',len(new),'fixed:',fixed_new,'orbits:',sum(fixed_new)//8)
    prior=comb(8,7)*comb(16,10)+comb(16,9)
    print('Total with central rule:',prior+len(new),'orbits:',9529+sum(fixed_new)//8)
    print('Remaining 17-label subsets:',comb(24,17)-prior-len(new),'orbits:',34064-sum(fixed_new)//8)
    return new


if __name__=='__main__':
    shadow(CORES)
