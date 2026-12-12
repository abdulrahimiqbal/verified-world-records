#!/usr/bin/env python3
r"""
Independent verifier for the Type-III (10, 7, 1, 4) elimination used in the
proof of 13 * tau(H) <= 3n + 3m + c for linear, F7-free, 3-uniform hypergraphs
with no nonempty 3-regular subhypergraph (Erdos Problem #757: c >= 7/13).

Verifies:
1. All 816 linear 7-edge hypergraphs on {0..9} extending
   e0 = {0,1,2}, e1 = {0,3,4}, e2 = {0,5,6}
   with deg(0) = deg(1) = 3, disjoint e5, e6 <= {2..9}, and degree sequence
   [3, 3, 2, 2, 2, 2, 2, 2, 2, 1]:
   - 720 have tau(H) <= 3 (an explicit 3-transversal).
   - 96 have tau(H) = 4 and lie in the symmetry orbits (preserving e0, e1, e2
     and fixing vertices 0, 1) of exactly 4 canonical representatives.
2. For each of the 4 canonical representatives R, EVERY ONE of the 420 triples
   of pairwise-disjoint pairs (m1, m2, m3) in {2..9} is intersected (all three
   pairs simultaneously hit) by some 4-transversal of R.
   Consequently, no Type-III component can survive after deleting a degree-3
   vertex u whose three incident edges meet R \ {0, 1} in three disjoint pairs.
"""

from itertools import combinations, permutations


def is_linear(edges):
    for i in range(len(edges)):
        for j in range(i + 1, len(edges)):
            if len(edges[i] & edges[j]) > 1:
                return False
    return True


def has_transversal_le(edges, k, verts=range(10)):
    for T in combinations(verts, k):
        Ts = set(T)
        if all(e & Ts for e in edges):
            return T
    return None


def all_transversals(edges, k, verts=range(10)):
    res = []
    for T in combinations(verts, k):
        Ts = set(T)
        if all(e & Ts for e in edges):
            res.append(frozenset(T))
    return res


def base_automorphisms():
    """Automorphisms fixing 0, 1, 2 and preserving {{3,4},{5,6}} and {7,8,9}."""
    auts = []
    for swap_34 in (False, True):
        for swap_56 in (False, True):
            for swap_pairs in (False, True):
                for p789 in permutations((7, 8, 9)):
                    a3, a4 = (4, 3) if swap_34 else (3, 4)
                    a5, a6 = (6, 5) if swap_56 else (5, 6)
                    if swap_pairs:
                        img34, img56 = (a5, a6), (a3, a4)
                    else:
                        img34, img56 = (a3, a4), (a5, a6)
                    perm = {
                        0: 0, 1: 1, 2: 2,
                        3: img34[0], 4: img34[1],
                        5: img56[0], 6: img56[1],
                        7: p789[0], 8: p789[1], 9: p789[2],
                    }
                    auts.append(perm)
    return auts


def apply_perm(edges, perm):
    return frozenset(frozenset(perm[v] for v in e) for e in edges)


def enumerate_420_triples():
    """All unordered triples of pairwise-disjoint 2-subsets of {2..9}."""
    verts = list(range(2, 10))
    triples = []
    for sub6 in combinations(verts, 6):
        s = list(sub6)
        a = s[0]
        for i in range(1, 6):
            b = s[i]
            rem4 = [s[j] for j in range(1, 6) if j != i]
            c = rem4[0]
            for j in range(1, 4):
                d = rem4[j]
                rem2 = [rem4[k] for k in range(1, 4) if k != j]
                triples.append((frozenset((a, b)), frozenset((c, d)), frozenset(rem2)))
    assert len(triples) == 420
    return triples


def main():
    base = [frozenset((0, 1, 2)), frozenset((0, 3, 4)), frozenset((0, 5, 6))]
    # Two edges containing 1 (and not 0, 2)
    pairs1 = list(combinations(range(3, 10), 2))
    triples29 = [frozenset(t) for t in combinations(range(2, 10), 3)]

    total = 0
    tau_le3 = 0
    tau4_graphs = []

    for i in range(len(pairs1)):
        e3 = frozenset((1,) + pairs1[i])
        for j in range(i + 1, len(pairs1)):
            if set(pairs1[i]) & set(pairs1[j]):
                continue
            e4 = frozenset((1,) + pairs1[j])
            edges5 = base + [e3, e4]
            if not is_linear(edges5):
                continue
            # e5, e6 disjoint triples in {2..9}, linear with edges5,
            # producing degree sequence [3, 3, 2^7, 1]
            valid_triples = [
                t for t in triples29
                if all(len(t & e) <= 1 for e in edges5)
            ]
            for a in range(len(valid_triples)):
                e5 = valid_triples[a]
                for b in range(a + 1, len(valid_triples)):
                    e6 = valid_triples[b]
                    if e5 & e6:
                        continue
                    edges = edges5 + [e5, e6]
                    degs = [sum(1 for e in edges if v in e) for v in range(10)]
                    if degs[0] != 3 or degs[1] != 3:
                        continue
                    if sorted(degs) != [1, 2, 2, 2, 2, 2, 2, 2, 3, 3]:
                        continue
                    total += 1
                    if has_transversal_le(edges, 3) is not None:
                        tau_le3 += 1
                    else:
                        tau4_graphs.append(frozenset(edges))

    print(f"Total Type-III candidates: {total}")
    print(f"  tau <= 3 (eliminated immediately): {tau_le3}")
    print(f"  tau = 4:                           {len(tau4_graphs)}")
    assert total == 816
    assert tau_le3 == 720
    assert len(tau4_graphs) == 96

    auts = base_automorphisms()
    assert len(auts) == 48
    unseen = set(tau4_graphs)
    reps = []
    for g in sorted(tau4_graphs, key=lambda x: sorted(sorted(e) for e in x)):
        if g not in unseen:
            continue
        reps.append(g)
        orb = {apply_perm(g, p) for p in auts}
        unseen -= orb
    assert not unseen
    print(f"Canonical orbits under base automorphisms: {len(reps)}")
    assert len(reps) == 4

    triples_420 = enumerate_420_triples()
    for idx, rep in enumerate(reps):
        t4s = all_transversals(list(rep), 4)
        for m1, m2, m3 in triples_420:
            ok = any((T & m1) and (T & m2) and (T & m3) for T in t4s)
            assert ok, f"Rep {idx} failed on {(m1, m2, m3)}"
        print(f"  Rep {idx}: {len(t4s)} 4-transversals cover all 420 disjoint-pair triples OK")

    print("ALL TYPE-III CHECKS PASSED (816 = 720 + 96, 4 orbits, 4x420 = 1680 triples covered).")


if __name__ == "__main__":
    main()
