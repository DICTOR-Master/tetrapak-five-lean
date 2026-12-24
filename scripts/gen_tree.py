#!/usr/bin/env python3
"""Search for the case tree that shows the five-tetrapak solid has no face-to-face tiling, in exact rational
arithmetic, and write it as a Lean term for `TetrapakFive.Tree` (checked in the kernel by `chk`).

Usage: python3 gen_tree.py <output directory>   (TetrapakFive: FiveTree1.lean, …, FiveTree.lean)

A state is a list of placed copies (rational motions `v -> A v + t`); copy 0 is the solid itself. A node takes a
placed copy `k` and three corners `i1 i2 i3` of one of its facets. The copy across that facet has those three
points among its corners, so its motion sends three corners `a b c` of the solid, at the same mutual distances, to
them; for each such `(a, b, c)` there are two motions (mirror images in the plane of the three points). Each is
either refuted because it is the same set as a placed copy `l` (a twin), or by a clash with a placed copy `l` (their common part is not a face of one of them: points `p`, `q`
of one copy, `p` not in the other, and a point of the open segment `pq` in both), or is placed and the search goes
on. The tree is closed when every branch ends in a clash.
"""
import itertools, sys
from fractions import Fraction as Fr

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def sc(s, a): return tuple(s * x for x in a)
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def sq(a): return dot(a, a)

C = [(0, 0, 0), (0, 0, 2), (1, -1, -1), (1, -1, 1), (1, 1, -1), (1, 1, 1), (2, 0, 0)]
C = [tuple(Fr(x) for x in v) for v in C]
H = [((-1, -1, 0), 0), ((-1, 1, 0), 0), ((-1, 0, -1), 0), ((1, -1, 0), 2), ((1, 1, 0), 2), ((1, 0, -1), 2), ((1, 0, 1), 2)]
H = [(tuple(Fr(x) for x in n), Fr(h)) for n, h in H]
FACETS = [[i for i, v in enumerate(C) if dot(n, v) == h] for n, h in H]
ID = (((Fr(1), Fr(0), Fr(0)), (Fr(0), Fr(1), Fr(0)), (Fr(0), Fr(0), Fr(1))), (Fr(0), Fr(0), Fr(0)))

def ap(M, v): return tuple(sum(M[0][i][j]*v[j] for j in range(3)) + M[1][i] for i in range(3))
def apl(M, v): return tuple(sum(M[0][i][j]*v[j] for j in range(3)) for i in range(3))
def pre(M, v):
    d = sub(v, M[1]); return tuple(sum(M[0][j][i]*d[j] for j in range(3)) for i in range(3))
def inP(v): return all(dot(n, v) <= h for n, h in H)
def inT(M, v): return inP(pre(M, v))
def halfs(M): return [(apl(M, n), h + dot(apl(M, n), M[1])) for n, h in H]

def solve3(rows, rhs):
    a = [list(r) + [b] for r, b in zip(rows, rhs)]
    for i in range(3):
        p = next((r for r in range(i, 3) if a[r][i] != 0), None)
        if p is None: return None
        a[i], a[p] = a[p], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for r in range(3):
            if r != i: a[r] = [x - a[r][i]*y for x, y in zip(a[r], a[i])]
    return tuple(a[r][3] for r in range(3))

def common(M, N):
    """corners of the common part of two copies"""
    hs = halfs(M) + halfs(N); pts = set()
    for (n1, h1), (n2, h2), (n3, h3) in itertools.combinations(hs, 3):
        p = solve3([n1, n2, n3], [h1, h2, h3])
        if p is not None and all(dot(n, p) <= h for n, h in hs): pts.add(p)
    return sorted(pts)

def clash_side(M, N, pts):
    """the common part (corners pts) is not a face of the copy M: (p, q, t) or None"""
    c = tuple(sum(p[i] for p in pts) / len(pts) for i in range(3))
    G = [ap(M, v) for v in C if all(dot(n, ap(M, v)) == h for n, h in halfs(M) if dot(n, c) == h)]
    for p in G:
        if not inT(N, p):
            s = Fr(1)
            while not inT(M, add(c, sc(s, sub(c, p)))): s /= 2
            return (p, add(c, sc(s, sub(c, p))), 1 / (1 + s))
    return None

CL = {}
def clash(M, N):
    if (M, N) not in CL: CL[(M, N)] = clash0(M, N)
    return CL[(M, N)]

def clash0(M, N):
    """None if the copies M, N are disjoint or meet in a common face; else (side, p, q, t)"""
    if M == N: return None
    cm = [ap(M, v) for v in C]; cn = [ap(N, v) for v in C]
    if any(all(dot(n, v) > h for v in cn) for n, h in halfs(M)): return None
    if any(all(dot(n, v) > h for v in cm) for n, h in halfs(N)): return None
    pts = common(M, N)
    if not pts: return None
    w = clash_side(M, N, pts)
    if w: return (True,) + w          # p, q in the placed copy M
    w = clash_side(N, M, pts)
    if w: return (False,) + w         # p, q in the new copy N
    return None

def motion_from(a, b, c, f1, f2, f3, sign):
    u, v = sub(b, a), sub(c, a); w = cross(u, v)
    U, V = sub(f2, f1), sub(f3, f1); W = sc(sign, cross(U, V))
    # A [u v w] = [U V W]
    rows = []
    for i in range(3):
        r = solve3([u, v, w], [U[i], V[i], W[i]])
        rows.append(r)
    A = tuple(rows); t = sub(f1, apl((A, None), a))
    return (A, t)

def cands(M, tri):
    f = [ap(M, C[i]) for i in tri]
    d = (sq(sub(f[0], f[1])), sq(sub(f[0], f[2])), sq(sub(f[1], f[2])))
    out = []
    for a, b, c in itertools.permutations(range(7), 3):
        if (sq(sub(C[a], C[b])), sq(sub(C[a], C[c])), sq(sub(C[b], C[c]))) == d:
            out.append((a, b, c, motion_from(C[a], C[b], C[c], f[0], f[1], f[2], 1),
                        motion_from(C[a], C[b], C[c], f[0], f[1], f[2], -1)))
    return out

O = (Fr(0), Fr(0), Fr(0))
NODES = [0]

def first_clash(S, N):
    cn = set(ap(N, v) for v in C)
    for l, M in enumerate(S):
        if set(ap(M, v) for v in C) == cn: return ("twin", l)
    for l, M in enumerate(S):
        w = clash(M, N)
        if w: return (l,) + w
    return None

def options(S, focus):
    """open (copy, corner triple) choices at the focus point, each with its candidate list"""
    out = []
    for k, M in enumerate(S):
        for fi, F in enumerate(FACETS):
            pts = [ap(M, C[i]) for i in F]
            if focus is not None and focus not in pts: continue
            if focus is None and k != 0: continue
            if any(l != k and all(p in [ap(L, v) for v in C] for p in pts) for l, L in enumerate(S)): continue
            best = None
            for tri in itertools.combinations(F, 3):
                tp = [ap(M, C[i]) for i in tri]
                if focus is not None and focus not in tp: continue
                if cross(sub(tp[1], tp[0]), sub(tp[2], tp[0])) == (0, 0, 0): continue
                cs = cands(M, tri)
                live = sum(1 for a, b, c, N1, N2 in cs for N in (N1, N2) if N not in S and first_clash(S, N) is None)
                dup = sum(1 for a, b, c, N1, N2 in cs for N in (N1, N2) if N in S and N != M)
                if dup: continue
                key = (live, len(cs))
                if best is None or key < best[0]: best = (key, k, fi, tri, cs)
            if best: out.append(best)
    return sorted(out, key=lambda o: o[0])

def search(S, depth, focus):
    """greedy: the open choice with the fewest surviving candidates; None if nothing is open or too deep"""
    opts = options(S, focus)
    if not opts or depth == 0: return None
    for key, k, fi, tri, cs in opts[:WIDTH]:
        kids = []; ok = True
        for a, b, c, N1, N2 in cs:
            subs = []
            for N in (N1, N2):
                w = first_clash(S, N)
                if w and w[0] == "twin": subs.append(w)
                elif w: subs.append(("clash",) + w)
                else:
                    t = search(S + [N], depth - 1, focus)
                    if t is None: ok = False; break
                    subs.append(t)
            if not ok: break
            kids.append((a, b, c, N1, N2, subs[0], subs[1]))
        if ok: return ("grow", k, tri, H[fi][0], kids)
    return None

WIDTH = 1
PART = 60000

def q(x):
    x = Fr(x)
    if x.denominator == 1: return str(x.numerator) if x >= 0 else "(%d)" % x.numerator
    return "(%d/%d)" % (x.numerator, x.denominator)
def vec(v): return "(V " + " ".join(q(x) for x in v) + ")"
def mot(M): return "(mkMot " + " ".join(q(x) for r in M[0] for x in r) + " " + " ".join(q(x) for x in M[1]) + ")"

def count(T):
    if T[0] in ("clash", "twin"): return (0, 1)
    g, l = 1, 0
    for k in T[4]:
        for s in k[5:7]:
            a, b = count(s); g += a; l += b
    return g, l

DEFS = []
STATES = []

def emit(T, stp, lenp, N, kp):
    """write the definition of a `grow` node, the state after it and the theorem that checks it (children
    first); returns the node's number"""
    _, k, tri, n, kids = T
    me = len(STATES)
    STATES.append("def st%d : ℕ → Mot := ext %s %d %s" % (me, stp, lenp, mot(N)))
    rows = []; deep = []
    for a, b, c, N1, N2, T1, T2 in kids:
        terms = []
        for Nc, Tc in ((N1, T1), (N2, T2)):
            if Tc[0] == "twin": terms.append(".twin %d" % Tc[1]); deep.append("growOK_twin")
            elif Tc[0] == "clash":
                _, l, side, p, qq, t = Tc
                terms.append(".clash %d %s %s %s %s" % (l, "true" if side else "false", vec(p), vec(qq), q(t)))
                deep.append("growOK_clash")
            else:
                ch = emit(Tc, "st%d" % me, lenp + 1, Nc, k)
                terms.append("tree%d" % ch); deep.append("(growOK_grow tree%d_ok)" % ch)
        rows.append("  .cons %d %d %d %s %s\n    (%s) (%s) <|" % (a, b, c, mot(N1), mot(N2), terms[0], terms[1]))
    proof = ""
    for i in range(0, len(deep), 2):
        proof += "    deep_cons %s %s <|\n" % (deep[i], deep[i + 1])
    DEFS.append("def tree%d : Tree := .grow %d %d %d %d %s <|\n%s\n  .nil\n\n"
                "theorem tree%d_ok : chk tree%d true %s %d %s %d 0 0 0 = true :=\n  chk_grow (by decide +kernel) <|\n%s    deep_nil\n"
                % (me, k, tri[0], tri[1], tri[2], vec(n), "\n".join(rows), me, me, stp, lenp, mot(N), kp, proof))
    return me

if __name__ == "__main__":
    import time
    T = None; t0 = time.time()
    for WIDTH, depth in ((1, 30), (2, 12), (3, 10)):
        T = search([ID], depth, O)
        print("width", WIDTH, "depth limit", depth, "found" if T else "none", "%.0f s" % (time.time() - t0), flush=True)
        if T: break
    if T is None: sys.exit("no tree")
    g, l = count(T)
    print("grow nodes", g, "leaves", l)
    root = emit(T, "(fun _ => idMot)", 0, ID, 0)
    DEFS[0] = "\n".join(STATES) + "\n\n" + DEFS[0]
    import os
    base = sys.argv[1]; parts = []; cur = []; size = 0
    for d in DEFS:
        cur.append(d); size += len(d)
        if size > PART: parts.append(cur); cur = []; size = 0
    if cur: parts.append(cur)
    for i, ds in enumerate(parts):
        imp = "TetrapakFive.Tree" if i == 0 else "TetrapakFive.FiveTree%d" % i
        doc = "Part %d of %d of the case tree of the five-tetrapak solid (the `grow` nodes with their checks, children first; in\nthe first part also the states). Written by\n`scripts/gen_tree.py`." % (i + 1, len(parts))
        open(os.path.join(base, "FiveTree%d.lean" % (i + 1)), "w").write(
            "module\n\npublic import %s\n\n@[expose] public section\n\n/-! %s -/\n\nnamespace TetrapakFive\n\n%s\nend TetrapakFive\n" % (imp, doc, "\n".join(ds)))
    open(os.path.join(base, "FiveTree.lean"), "w").write("""module

public import TetrapakFive.FiveTree%d

@[expose] public section

/-!
# The case tree of the five-tetrapak solid

Written by `scripts/gen_tree.py` (%d `grow` nodes, %d leaves, in the modules `FiveTree1` to `FiveTree%d`). The
tree starts from the solid itself and looks only at facets through its corner `(0, 0, 0)`. Every `grow` node
`treeN` has its own theorem `treeN_ok` (its Boolean part decided in the kernel; `stN` is the state after it).
-/

namespace TetrapakFive

/-- the case tree -/
def fiveTree : Tree := tree%d

theorem fiveTree_ok : chk fiveTree true (fun _ => idMot) 0 idMot 0 0 0 0 = true := tree%d_ok

/-- **the five-tetrapak solid has no face-to-face tiling** -/
theorem five_not_tiles : ¬ TilesFaceToFace five := not_tiles_of_chk fiveTree_ok

end TetrapakFive
""" % (len(parts), g, l, len(parts), root, root))
    print("parts", len(parts))
