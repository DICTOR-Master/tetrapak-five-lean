#!/usr/bin/env python3
"""Write the Lean certificates of the periodic face-to-face tilings of the five convex solids of at most four
tetrapaks (TetrapakFive/Small*.lean) from the study data, after running the same Boolean checks as `Cert.check`
and `Cert.ftfOK` in exact rational arithmetic.

Usage: python3 gen_small.py <results_q3.json> <output directory>
"""
import itertools, json, sys, math
from fractions import Fraction as Fr

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def det3(a, b, c): return dot(a, cross(b, c))
def prim(n):
    g = 0
    for x in n: g = math.gcd(g, abs(x))
    v = tuple(x // g for x in n)
    for x in v:
        if x != 0:
            return v if x > 0 else tuple(-y for y in v)
def hi(n, U): return max(dot(n, u) for u in U)
def lo(n, U): return min(dot(n, u) for u in U)
def sepN(n, U, W): return hi(n, U) <= lo(n, W) or hi(n, W) <= lo(n, U)
def strictN(n, U, W): return hi(n, U) < lo(n, W)
def touchN(n, U, W):
    h = hi(n, U)
    if not h <= lo(n, W): return False
    A = [u for u in U if dot(n, u) == h]; B = [w for w in W if dot(n, w) == h]
    return all(a in B for a in A) and all(b in A for b in B) and h == lo(n, W)
def touch(n, U, W): return strictN(n, U, W) or strictN(n, W, U) or touchN(n, U, W) or touchN(n, W, U)

def triangulate(pts):
    """tetrahedra (index 4-tuples) on the corners only: the first corner joined to a fan of every facet that
    does not contain it; the checks below verify volume and separation exactly"""
    n = len(pts); fac = {}
    for i, j, k in itertools.combinations(range(n), 3):
        nm = cross(sub(pts[j], pts[i]), sub(pts[k], pts[i]))
        if nm == (0, 0, 0): continue
        sd = [dot(nm, sub(p, pts[i])) for p in pts]
        if all(x <= 0 for x in sd) or all(x >= 0 for x in sd):
            fac[frozenset(q for q in range(n) if sd[q] == 0)] = nm
    tets = []
    for key, nm in fac.items():
        if 0 in key: continue
        idx = sorted(key)
        c = tuple(sum(pts[q][r] for q in idx) / len(idx) for r in range(3))
        e1 = sub(pts[idx[0]], c); e2 = cross(nm, e1)
        idx.sort(key=lambda q: math.atan2(float(dot(sub(pts[q], c), e2)), float(dot(sub(pts[q], c), e1))))
        for a in range(1, len(idx) - 1):
            tets.append((0, idx[0], idx[a], idx[a + 1]))
    return tets

NAMES = [("one", "tetrapak", "the tetrapak"), ("two", "two", "the solid of two tetrapaks"),
         ("three", "three", "the solid of three tetrapaks"), ("fourA", "fourA", "the first solid of four tetrapaks"),
         ("fourB", "fourB", "the second solid of four tetrapaks (the octahedron)")]

def lit(v): return "![" + ", ".join(str(x) for x in v) + "]"

def build(row):
    corners = [tuple(v) for v in row["corners"]]
    mots = []
    for (p, s), t in row["placements"]:
        A = [[0]*3 for _ in range(3)]
        for i in range(3): A[i][p[i]] = s[i]
        mots.append((A, tuple(t)))
    basis = [tuple(v) for v in row["lattice"]]
    if det3(*basis) < 0: basis[1], basis[2] = basis[2], basis[1]
    delta = det3(*basis)
    assert delta > 0
    ap = lambda M, v: tuple(sum(M[0][i][j]*v[j] for j in range(3)) + M[1][i] for i in range(3))
    # move every copy by a lattice vector as close to the first copy as possible (smaller reach)
    cen = lambda pts: tuple(Fr(sum(p[i] for p in pts), len(pts)) for i in range(3))
    c0 = cen([ap(mots[0], v) for v in corners])
    for k in range(len(mots)):
        ck = cen([ap(mots[k], v) for v in corners]); best = None
        for x in itertools.product(range(-4, 5), repeat=3):
            sh = tuple(x[0]*basis[0][i] + x[1]*basis[1][i] + x[2]*basis[2][i] for i in range(3))
            d = sub(add(ck, sh), c0); key = (dot(d, d), x)
            if best is None or key < best[0]: best = (key, sh)
        mots[k] = (mots[k][0], add(mots[k][1], best[1]))
    copies = [[ap(M, v) for v in corners] for M in mots]
    allc = [v for c in copies for v in c]
    dual = [cross(basis[(r+1) % 3], basis[(r+2) % 3]) for r in range(3)]
    reach = 0
    while not all(dot(dual[r], u) - dot(dual[r], w) < (reach + 1)*delta for r in range(3) for u in allc for w in allc):
        reach += 1
    tets = triangulate(corners)
    tetpts = lambda k, t: [copies[k][i] for i in t]
    vol = sum(Fr(abs(det3(sub(b, a), sub(d, b), sub(e, d))), 6) for k in range(len(mots)) for t in tets
              for a, b, d, e in [tetpts(k, t)])
    assert vol == delta, (vol, delta)
    # tasks
    rng = range(-reach, reach + 1)
    lat = lambda x: tuple(x[0]*basis[0][i] + x[1]*basis[1][i] + x[2]*basis[2][i] for i in range(3))
    tasks = []
    for i in range(len(mots)):
        for j in range(len(mots)):
            for x in itertools.product(rng, repeat=3):
                if i == j and x == (0, 0, 0): continue
                tasks.append(("touch", copies[i], [add(v, lat(x)) for v in copies[j]]))
    for k in range(len(mots)):
        for p in range(len(tets)):
            for q in range(len(tets)):
                if p != q: tasks.append(("sep", tetpts(k, tets[p]), tetpts(k, tets[q])))
    # candidate normals: facet normals, edge cross products, small integer vectors
    cand = []
    def addc(n):
        if any(n):
            n = prim(n)
            if n not in cand: cand.append(n)
    pts = copies[0]
    for c in copies:
        for a, b, d in itertools.combinations(c, 3): addc(cross(sub(b, a), sub(d, a)))
    for n in itertools.product(range(-3, 4), repeat=3): addc(n)
    ok = lambda kind, n, U, W: touch(n, U, W) if kind == "touch" else sepN(n, U, W)
    remaining = list(range(len(tasks))); chosen = []
    cover = {}
    while remaining:
        best = None; bestc = []
        for n in cand:
            if n in chosen: continue
            cv = [t for t in remaining if ok(tasks[t][0], n, tasks[t][1], tasks[t][2])]
            if len(cv) > len(bestc): best, bestc = n, cv
        assert best is not None, ("no normal for a task", tasks[remaining[0]])
        chosen.append(best); s = set(bestc); remaining = [t for t in remaining if t not in s]
    # final emulation of the checks
    assert all(any(sepN(n, U, W) for n in chosen) for kind, U, W in tasks)
    assert all(any(touch(n, U, W) for n in chosen) for kind, U, W in tasks if kind == "touch")
    return corners, mots, basis, reach, chosen, tets, len(tasks)

def emit(short, solid, words, row, outdir):
    corners, mots, basis, reach, normals, tets, ntasks = build(row)
    C = short[0].upper() + short[1:]
    L = []
    L.append("module\n\npublic import TetrapakFive.Periodic\n\n@[expose] public section\n")
    L.append("/-!\n# %s tiles space face to face\n\nA periodic tiling with %d copies in each period, given as a certificate (`Cert`) whose checks `Cert.check`\n(a tiling) and `Cert.ftfOK` (face to face) are decided in the kernel. Written by `scripts/gen_small.py`.\n-/\n" % (words[0].upper() + words[1:], len(mots)))
    L.append("namespace TetrapakFive\n\nopen Set\n")
    L.append("/-- the corners -/\ndef %sCorners : List Q3 := [%s]\n" % (short, ", ".join(lit(v) for v in corners)))
    L.append("/-- the placed copies of one period -/\ndef %sMots : Fin %d → Mot := ![\n%s]\n" % (short, len(mots),
             ",\n".join("  ⟨![%s], %s⟩" % (", ".join(lit(r) for r in A), lit(t)) for A, t in mots)))
    L.append("/-- normals of the separating and contact planes -/\ndef %sNormals : List Q3 :=\n  [%s]\n" % (short, ", ".join(lit(n) for n in normals)))
    L.append("/-- the period lattice -/\ndef %sBasis : Fin 3 → Q3 := ![%s]\n" % (short, ", ".join(lit(b) for b in basis)))
    L.append("/-- **the certificate** -/\ndef %sCert : Cert where\n  corners := %sCorners\n  m := %d\n  mot := %sMots\n  basis := %sBasis\n  reach := %d\n  normals := %sNormals\n  tets := [%s]\n" % (
        short, short, len(mots), short, short, reach, short, ", ".join("(%d, %d, %d, %d)" % t for t in tets)))
    L.append("theorem %sCert_check : %sCert.check = true := by decide +kernel\n" % (short, short))
    L.append("theorem %sCert_ftf : %sCert.ftfOK = true := by decide +kernel\n" % (short, short))
    L.append("theorem %sCert_piece : %sCert.piece = %s := by\n  simp only [Cert.piece, hullL, %sCert, %sCorners, %s, cornerSet_cons, cornerSet_nil, toSp_lit,\n    insert_empty_eq]\n  push_cast\n  rfl\n" % (short, short, solid, short, short, solid))
    L.append("/-- **%s tiles space face to face** -/\ntheorem %s_tiles : TilesFaceToFace %s :=\n  %sCert_piece ▸ Cert.tilesFaceToFace %sCert_check %sCert_ftf\n" % (words, short, solid, short, short, short))
    L.append("end TetrapakFive\n")
    open("%s/Small%s.lean" % (outdir, C), "w").write("\n".join(L))
    print(short, "copies", len(mots), "reach", reach, "normals", len(normals), "tets", len(tets), "pairs checked", ntasks)

if __name__ == "__main__":
    R = json.load(open(sys.argv[1]))
    rows = [R["1"]["rows"][0], R["2"]["rows"][0], R["3"]["rows"][0], R["4"]["rows"][0], R["4"]["rows"][1]]
    for (short, solid, words), row in zip(NAMES, rows):
        emit(short, solid, words, row, sys.argv[2])
