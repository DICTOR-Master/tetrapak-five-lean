#!/usr/bin/env python3
"""Write TetrapakFive/Complexes.lean: the convex solids of two, three and four tetrapaks are complexes of
tetrapaks (`IsTetrapakComplex`), from the cells in the study data, in exact rational arithmetic.

Usage: python3 gen_complex.py <results_q3.json> <output .lean file>

For each solid: its facets; for each cell the four barycentric coordinates as linear forms; the planes of cell
faces inside the solid (the proof splits into cases along them, and in each case names a cell or finds the case
empty); a signed permutation and shift carrying the tetrapak to each cell; normals of planes that carry the
common face of every two cells.
"""
import itertools, json, sys, math
from fractions import Fraction as Fr

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def prim(n, h):
    den = 1
    for x in list(n) + [h]: den = den * Fr(x).denominator // math.gcd(den, Fr(x).denominator)
    v = [int(Fr(x) * den) for x in list(n) + [h]]
    g = 0
    for x in v[:3]: g = math.gcd(g, abs(x))
    return tuple(Fr(x, g) for x in v[:3]), Fr(v[3], g)

TP = [(0, 0, 0), (0, 0, 2), (1, -1, 1), (1, 1, 1)]

def facets(C):
    out = {}
    for a, b, c in itertools.combinations(C, 3):
        n = cross(sub(b, a), sub(c, a))
        if n == (0, 0, 0): continue
        s = [dot(n, sub(p, a)) for p in C]
        if all(x >= 0 for x in s): n = tuple(-x for x in n)
        elif not all(x <= 0 for x in s): continue
        n, h = prim(n, dot(n, a)); out[(n, h)] = 1
    return list(out)

def bary(cell):
    out = []
    for k in range(4):
        o = [cell[j] for j in range(4) if j != k]
        n = cross(sub(o[1], o[0]), sub(o[2], o[0])); h = dot(n, o[0]); c = dot(n, cell[k]) - h
        out.append((tuple(Fr(x, c) for x in n), Fr(-h, c)))
    return out

def r(x):
    x = Fr(x)
    return "(%d : ℝ)" % x.numerator if x.denominator == 1 else "(%d / %d : ℝ)" % (x.numerator, x.denominator)
def form(n, c): return "(%s + %s * z 0 + %s * z 1 + %s * z 2)" % (r(c), r(n[0]), r(n[1]), r(n[2]))
def lit(v): return "![" + ", ".join(str(Fr(x)) for x in v) + "]"

def hi(n, U): return max(dot(n, u) for u in U)
def lo(n, U): return min(dot(n, u) for u in U)
def touchN(n, U, W):
    h = hi(n, U)
    if not h <= lo(n, W): return False
    A = [u for u in U if dot(n, u) == h]; B = [w for w in W if dot(n, w) == h]
    return all(a in B for a in A) and all(b in A for b in B) and h == lo(n, W)
def touch(n, U, W): return hi(n, U) < lo(n, W) or hi(n, W) < lo(n, U) or touchN(n, U, W) or touchN(n, W, U)

def solid(name, m, C, cells):
    C = [tuple(v) for v in C]; cells = [[tuple(v) for v in c] for c in cells]
    assert len(cells) == m
    F = facets(C)
    for c in cells:
        for v in c:
            assert v in C or any(tuple(Fr(a[i] + b[i], 2) for i in range(3)) == v for a in C for b in C), v
    inner = []
    for c in cells:
        for a, b, d in itertools.combinations(c, 3):
            n = cross(sub(b, a), sub(d, a)); n, h = prim(n, dot(n, a))
            neg = (tuple(-x for x in n), -h)
            if (n, h) in F or neg in F or (n, h) in inner or neg in inner: continue
            inner.append((n, h))
    mots = []
    for c in cells:
        found = None
        for perm in itertools.permutations(range(3)):
            for sg in itertools.product((1, -1), repeat=3):
                A = [[sg[i] if perm[i] == j else 0 for j in range(3)] for i in range(3)]
                for q in c:
                    t = sub(q, tuple(sum(A[i][j]*TP[0][j] for j in range(3)) for i in range(3)))
                    img = [tuple(sum(A[i][j]*p[j] for j in range(3)) + t[i] for i in range(3)) for p in TP]
                    if sorted(img) == sorted(c): found = (A, t)
        assert found; mots.append(found)
    cand = []
    for n in itertools.product(range(-3, 4), repeat=3):
        if any(n): cand.append(n)
    normals = []
    for i in range(m):
        for j in range(m):
            if i != j and not any(touch(n, cells[i], cells[j]) for n in normals):
                n = next(n for n in cand if touch(n, cells[i], cells[j])); normals.append(n)
    L = []
    L.append("/-! ## `%s` -/\n" % name)
    L.append("/-- the corners of `%s` -/\ndef %sHull : List Q3 := [%s]\n" % (name, name, ", ".join(lit(v) for v in C)))
    L.append("theorem %s_eq_hullL : %s = hullL %sHull := by\n  simp only [hullL, %sHull, %s, cornerSet_cons, cornerSet_nil, toSp_lit, insert_empty_eq]\n  push_cast\n  rfl\n" % (name, name, name, name, name))
    L.append("/-- the cells of `%s` -/\ndef %sCells : Fin %d → List Q3 := ![\n%s]\n" % (name, name, m, ",\n".join("  [" + ", ".join(lit(v) for v in c) + "]" for c in cells)))
    L.append("/-- the motions carrying the tetrapak to the cells -/\ndef %sCellMot : Fin %d → Mot := ![\n%s]\n" % (name, m, ",\n".join("  ⟨![%s], %s⟩" % (", ".join(lit(row) for row in A), lit(t)) for A, t in mots)))
    L.append("/-- normals of the planes between the cells -/\ndef %sCellNormals : List Q3 := [%s]\n" % (name, ", ".join(lit(n) for n in normals)))
    for k, c in enumerate(cells):
        B = bary(c)
        L.append("theorem %s_cell%d (z : Space) (h0 : 0 ≤ %s)\n    (h1 : 0 ≤ %s)\n    (h2 : 0 ≤ %s)\n    (h3 : 0 ≤ %s) :\n    z ∈ hullL (%sCells %d) := by\n  show z ∈ hullL [%s]\n  rw [hullL_four]\n  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_\n  apply space_ext3 <;> first | (simp; done) | (simp; ring)\n"
                 % (name, k, form(*B[0]), form(*B[1]), form(*B[2]), form(*B[3]), name, k, ", ".join(lit(v) for v in c)))
    fs = ["f%d" % i for i in range(len(F))]
    P = ["theorem %s_cover : %s ⊆ ⋃ i, hullL (%sCells i) := by\n  intro z hz\n  rw [%s_eq_hullL] at hz" % (name, name, name, name)]
    for i, (n, h) in enumerate(F):
        P.append("  have f%d := hull_le_of_corners (n := %s) (h := %s) (by decide +kernel) z hz" % (i, lit(n), str(h)))
    P.append("  simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at %s" % " ".join(fs))
    P.append("  push_cast at %s" % " ".join(fs))
    for i, (n, h) in enumerate(inner):
        P.append("  rcases le_total (%s * z 0 + %s * z 1 + %s * z 2) %s with s%d | s%d <;>" % (r(n[0]), r(n[1]), r(n[2]), r(h), i, i))
    P.append("  first")
    for k in range(m):
        P.append("  | exact mem_iUnion.mpr ⟨%d, %s_cell%d z (by linarith) (by linarith) (by linarith) (by linarith)⟩" % (k, name, k))
    P.append("  | (exfalso; linarith)\n")
    L.append("\n".join(P))
    L.append("/-- **`%s` is a complex of %d tetrapaks** -/\ntheorem %s_complex' : IsTetrapakComplex %d %s :=\n  complex_of_checks %sHull %s_eq_hullL %sCells %sCellMot %sCellNormals %s_cover (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n" % (name, m, name, m, name, name, name, name, name, name, name))
    print(name, "cells", m, "facets", len(F), "inner planes", len(inner), "normals", len(normals))
    return "\n".join(L)

if __name__ == "__main__":
    R = json.load(open(sys.argv[1]))
    rows = [("two", 2, R["2"]["rows"][0]), ("three", 3, R["3"]["rows"][0]), ("fourA", 4, R["4"]["rows"][0]), ("fourB", 4, R["4"]["rows"][1])]
    out = ["module\n\npublic import TetrapakFive.Complex\n\n@[expose] public section\n\n/-!\n# The convex solids of two, three and four tetrapaks are complexes of tetrapaks\n\nWritten by `scripts/gen_complex.py`. For each solid: its cells, a motion carrying the tetrapak to each cell, the\nproof that the cells cover the solid (cases along the planes of the cell faces inside the solid), and the Boolean\nchecks of `complex_of_checks`.\n-/\n\nnamespace TetrapakFive\n\nopen Set\n"]
    for name, m, row in rows: out.append(solid(name, m, row["corners"], row["cells"]))
    out.append("end TetrapakFive\n")
    open(sys.argv[2], "w").write("\n".join(out))
