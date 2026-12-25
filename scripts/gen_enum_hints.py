#!/usr/bin/env python3
"""Write the hints of Enum.lean: for each build order of 1..4 cells of the tetrapak tiling (the list `seqs n` of
Statement.lean, same order), either two corners whose midpoint lies outside every cell (`wit`) or a named solid and a motion
(signed permutation + translation) carrying its cells onto the cells of the build order (`mat`). Exact arithmetic.
Usage: python3 scripts/gen_enum_hints.py > TetrapakFive/EnumHints.lean"""
import itertools as it
from fractions import Fraction as Fr
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
def refl(v, a, b, c):
    n = cross(sub(b, a), sub(c, a)); s = Fr(2 * dot(n, sub(v, a)), dot(n, n)); return tuple(Fr(x) - s * y for x, y in zip(v, n))
BASE = [(0, 0, 0), (0, 0, 2), (1, -1, 1), (1, 1, 1)]
def nbrs(c):
    return [[c[i] for i in range(4) if i != k] + [refl(c[k], *[c[i] for i in range(4) if i != k])] for k in range(4)]
same = lambda c, d: set(c) == set(d)
mem = lambda d, S: any(same(d, c) for c in S)
def seqs(n):
    L = [[BASE]]
    for _ in range(n - 1):
        L = [S + [d] for S in L for c in S for d in nbrs(c) if not mem(d, S)]
    return L
def outside(p, c):
    for k in range(4):
        o = [c[i] for i in range(4) if i != k]; a, b, d = o; n = cross(sub(b, a), sub(d, a))
        s = dot(n, sub(c[k], a))
        if all(s * dot(n, sub(v, a)) >= 0 for v in c) and s * dot(n, sub(p, a)) < 0: return True
    return False
NAMED = [[BASE],
 [[(0,0,0),(0,0,2),(1,-1,1),(1,1,1)], [(0,0,0),(1,-1,1),(1,1,1),(2,0,0)]],
 [[(0,0,0),(0,0,2),(1,-1,1),(1,1,1)], [(0,0,0),(1,-1,-1),(1,-1,1),(2,0,0)], [(0,0,0),(1,-1,1),(1,1,1),(2,0,0)]],
 [[(0,0,0),(0,0,2),(1,-1,1),(1,1,1)], [(0,0,0),(1,-1,-1),(1,-1,1),(2,0,0)], [(0,0,0),(1,-1,1),(1,1,1),(2,0,0)], [(1,-1,-1),(1,-1,1),(2,-2,0),(2,0,0)]],
 [[(0,0,0),(0,0,2),(1,-1,1),(1,1,1)], [(0,0,0),(1,-1,1),(1,1,1),(2,0,0)], [(0,0,2),(1,-1,1),(1,1,1),(2,0,2)], [(1,-1,1),(1,1,1),(2,0,0),(2,0,2)]]]
OH = []
for p in it.permutations(range(3)):
    for s in it.product((1, -1), repeat=3):
        OH.append([[s[i] if j == p[i] else 0 for j in range(3)] for i in range(3)])
def ap(A, t, v): return tuple(sum(A[i][j] * v[j] for j in range(3)) + t[i] for i in range(3))
def match(P, S):
    if len(P) != len(S): return None
    C = [v for c in S for v in c]; CP = [v for c in P for v in c]
    for A in OH:
        for b in CP:
            for target in C:
                t = sub(target, ap(A, (0, 0, 0), b))
                Pm = [[ap(A, t, v) for v in c] for c in P]
                if all(mem(c, S) for c in Pm) and all(mem(d, Pm) for d in S): return A, t
    return None
def q(x):
    x = Fr(x); return str(x.numerator) if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℚ)"
def v3(v): return "![" + ", ".join(q(x) for x in v) + "]"
out = ["module", "", "public import TetrapakFive.EnumCore", "", "@[expose] public section", "",
       "/-! Hints for `Enum.lean`, written by `scripts/gen_enum_hints.py` (one per build order, in the order of `seqs n`). -/", "",
       "namespace TetrapakFive", ""]
for n in range(1, 5):
    H = []
    for S in seqs(n):
        C = [v for c in S for v in c]; h = None
        for u, w in it.combinations(C, 2):
            p = tuple(Fr(x + y, 2) for x, y in zip(u, w))
            if all(outside(p, c) for c in S): h = f".wit {v3(u)} {v3(w)}"; break
        if h is None:
            for k, P in enumerate(NAMED):
                m = match(P, S)
                if m: A, t = m; h = f".mat {k} ⟨![{', '.join(v3(r) for r in A)}], {v3(t)}⟩"; break
        assert h is not None, S
        H.append(h)
    out.append(f"/-- the hints for the {len(H)} build orders of {n} cells -/")
    out.append(f"def hints{n} : List Hint := [")
    out.append(",\n".join("  " + h for h in H) + "]")
    out.append("")
    import sys; print(n, len(H), sum(h.startswith('.wit') for h in H), file=sys.stderr)
out.append("end TetrapakFive")
print("\n".join(out))
