#!/usr/bin/env python3
"""Write the Lean certificate of a periodic tiling of space by copies of the five-tetrapak solid (not face to face;
Theorem 1 excludes face to face) from the SAT search output (scripts/five_tile.py, saved as scripts/data/five_sol.json), after running the Boolean checks
of `Cert.check` in exact rational arithmetic (the routines of gen_small.py, with plain separation for every pair).

Usage: python3 scripts/gen_five_tiling.py scripts scripts/data/five_sol.json TetrapakFive
(writes FiveTilesSep.lean and FiveTiles.lean into the last directory)
"""
import sys, json, importlib
sys.path.insert(0, sys.argv[1])
G = importlib.import_module("gen_small")
G.touch = G.sepN          # no face-to-face requirement: any weak separation will do
sol = json.load(open(sys.argv[2]))
FIVE = [(0, 0, 0), (0, 0, 2), (1, -1, -1), (1, -1, 1), (1, 1, -1), (1, 1, 1), (2, 0, 0)]
def best_basis(P, placements):
    """a basis of the period lattice with the smallest reach (fewest separation checks), from short lattice vectors;
    the reach as computed by gen_small.build after moving each copy close to the first"""
    import itertools as it
    from fractions import Fraction as Fr
    det = lambda a, b, c: a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
    mots = []
    for p, s, t in placements:
        A = [[0]*3 for _ in range(3)]
        for i in range(3): A[i][p[i]] = s[i]
        mots.append((A, tuple(t)))
    ap = lambda M, v: tuple(sum(M[0][i][j]*v[j] for j in range(3)) + M[1][i] for i in range(3))
    def reach_of(B):
        B = [tuple(b) for b in B]
        if det(*B) < 0: B[1], B[2] = B[2], B[1]
        delta = det(*B)
        cen = lambda pts: tuple(Fr(sum(p[i] for p in pts), len(pts)) for i in range(3))
        c0 = cen([ap(mots[0], v) for v in FIVE]); ms = []
        for M in mots:
            ck = cen([ap(M, v) for v in FIVE]); best = None
            for x in it.product(range(-4, 5), repeat=3):
                sh = tuple(x[0]*B[0][i] + x[1]*B[1][i] + x[2]*B[2][i] for i in range(3))
                d = tuple(ck[i] + sh[i] - c0[i] for i in range(3)); key = (G.dot(d, d), x)
                if best is None or key < best[0]: best = (key, sh)
            ms.append((M[0], tuple(M[1][i] + best[1][i] for i in range(3))))
        allc = [ap(M, v) for M in ms for v in FIVE]
        dual = [G.cross(B[(r+1) % 3], B[(r+2) % 3]) for r in range(3)]
        r = 0
        while not all(G.dot(dual[k], u) - G.dot(dual[k], w) < (r + 1)*delta for k in range(3) for u in allc for w in allc): r += 1
        return r
    vecs = sorted([[sum(c[k]*P[k][i] for k in range(3)) for i in range(3)] for c in it.product(range(-3, 4), repeat=3) if any(c)],
                  key=lambda v: (sum(x*x for x in v), [-x for x in v]))[:30]
    D = abs(det(*P))
    return min((reach_of(B), [[-x for x in b] for b in B], B) for B in it.combinations(vecs, 3) if abs(det(*B)) == D)[2]
sol["period"] = [list(b) for b in best_basis(sol["period"], sol["placements"])]
row = {"corners": FIVE, "placements": [[[p, s], t] for p, s, t in sol["placements"]], "lattice": sol["period"]}
corners, mots, basis, reach, normals, tets, ntasks = G.build(row)
lit = G.lit
m = len(mots)
HDR = ("module\n\npublic import TetrapakFive.%s\n\n@[expose] public section\n\n/-!\n# %s\n\n"
       "A periodic tiling by %d copies of `five` in each period (mirror images included), given as a certificate (`Cert`)\n"
       "whose check `Cert.check` is decided in the kernel; `Cert.tiles` makes it a tiling of space. By Theorem 1\n"
       "(`five_not_tilesFaceToFace`) no tiling by copies of `five` is face to face, this one included.\n"
       "Found by an exact cover search of the cells of the tetrapak tiling (scripts/five_tile.py); written by\n"
       "scripts/gen_five_tiling.py.\n-/\n\nnamespace TetrapakFive\n\nopen Set\n\n")
S = [HDR % ("Periodic", "The certificate of the tiling of `five` and its separation checks (assembled in `FiveTiles.lean`)", m),
     "/-- the corners of `five` -/\ndef fiveTCorners : List Q3 := [%s]\n\n" % ", ".join(lit(v) for v in corners),
     "/-- the placed copies of one period -/\ndef fiveTMots : Fin %d → Mot := ![\n%s]\n\n" % (m,
        ",\n".join("  ⟨![%s], %s⟩" % (", ".join(lit(r) for r in A), lit(t)) for A, t in mots)),
     "/-- normals of the separating planes -/\ndef fiveTNormals : List Q3 :=\n  [%s]\n\n" % ", ".join(lit(n) for n in normals),
     "/-- the period lattice -/\ndef fiveTBasis : Fin 3 → Q3 := ![%s]\n\n" % ", ".join(lit(b) for b in basis),
     "/-- **the certificate** -/\ndef fiveTCert : Cert where\n  corners := fiveTCorners\n  m := %d\n  mot := fiveTMots\n"
     "  basis := fiveTBasis\n  reach := %d\n  normals := fiveTNormals\n  tets := [%s]\n\n" % (m, reach,
        ", ".join("(%d, %d, %d, %d)" % t for t in tets)),
     "theorem fiveT_base : (fiveTCert.orthoOK && fiveTCert.normalsOK && fiveTCert.detOK && fiveTCert.reachOK &&\n"
     "    fiveTCert.tetsIdxOK && fiveTCert.tetSepOK && fiveTCert.volOK) = true := by decide +kernel\n\n",
     "/-- the separation check of copy `i` against copy `j` (one entry of `Cert.sepRow`) -/\n"
     "def fiveTSep (i j : Fin fiveTCert.m) : Bool :=\n"
     "  (rng fiveTCert.reach).all fun a => (rng fiveTCert.reach).all fun b => (rng fiveTCert.reach).all fun d =>\n"
     "    (i == j && a == 0 && b == 0 && d == 0) ||\n"
     "      sepAny fiveTCert.normals (fiveTCert.copyL i) (shiftL (fiveTCert.latQ ![a, b, d]) (fiveTCert.copyL j))\n\n",
     "".join("theorem fiveT_%d_%d : fiveTSep ⟨%d, by decide⟩ ⟨%d, by decide⟩ = true := by decide +kernel\n" % (i, j, i, j)
             for i in range(m) for j in range(m)),
     "end TetrapakFive\n"]
T = [HDR % ("FiveTilesSep", "The five-tetrapak solid tiles space (not face to face)", m),
     "theorem fiveT_sep (i j : Fin fiveTCert.m) : fiveTSep i j = true := by\n"
     "  obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j\n"
     "  change i < %d at hi; change j < %d at hj\n"
     "  interval_cases i <;> interval_cases j\n"
     "  exacts [%s]\n\n" % (m, m, ", ".join("fiveT_%d_%d" % (i, j) for i in range(m) for j in range(m))),
     "theorem fiveTCert_check : fiveTCert.check = true :=\n"
     "  Cert.check_of_rows fiveT_base fun i => List.all_eq_true.mpr fun j _ => fiveT_sep i j\n\n",
     "theorem fiveTCert_piece : fiveTCert.piece = five := by\n  simp only [Cert.piece, hullL, fiveTCert, fiveTCorners, five, "
     "cornerSet_cons, cornerSet_nil, toSp_lit,\n    insert_empty_eq]\n  push_cast\n  rfl\n\n",
     "/-- **the five-tetrapak solid tiles space**: copies of it (isometric images, mirror images included) cover space\n"
     "and have pairwise disjoint interiors, locally finitely -/\n"
     "theorem five_tiles' : ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling five g :=\n"
     "  ⟨_, _, fiveTCert_piece ▸ Cert.tiles fiveTCert_check⟩\n\n",
     "end TetrapakFive\n"]
import os
open(os.path.join(sys.argv[3], "FiveTilesSep.lean"), "w").write("".join(S))
open(os.path.join(sys.argv[3], "FiveTiles.lean"), "w").write("".join(T))
print("copies", len(mots), "reach", reach, "normals", len(normals), "tets", len(tets), "pairs checked", ntasks, "FINAL ok")
