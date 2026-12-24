module

public import TetrapakFive.Periodic

@[expose] public section

/-!
# The solid of two tetrapaks tiles space face to face

A periodic tiling with 6 copies in each period, given as a certificate (`Cert`) whose checks `Cert.check`
(a tiling) and `Cert.ftfOK` (face to face) are decided in the kernel. Written by `scripts/gen_small.py`.
-/

namespace TetrapakFive

open Set

/-- the corners -/
def twoCorners : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]

/-- the placed copies of one period -/
def twoMots : Fin 6 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, -1]], ![0, 0, 2]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![2, 0, 2]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![2, 0, 0]⟩]

/-- normals of the separating and contact planes -/
def twoNormals : List Q3 :=
  [![3, 3, 1], ![3, -2, 2], ![1, -1, -3], ![2, -3, -2], ![2, 3, -3], ![1, 0, -1], ![3, 0, 2], ![1, -1, 0], ![0, 1, -1], ![1, 3, 1], ![3, 2, 1], ![2, 3, 1], ![2, 1, 3], ![1, 1, 0], ![0, 1, 1], ![1, 0, 1], ![3, 2, 0], ![2, 0, 3], ![0, 1, 0], ![3, 2, -1], ![3, -1, 2], ![2, 3, -1], ![2, -1, 3], ![2, -1, -3], ![2, -3, -1], ![0, 0, 1]]

/-- the period lattice -/
def twoBasis : Fin 3 → Q3 := ![![2, 0, 0], ![0, 2, 0], ![2, 2, 2]]

/-- **the certificate** -/
def twoCert : Cert where
  corners := twoCorners
  m := 6
  mot := twoMots
  basis := twoBasis
  reach := 3
  normals := twoNormals
  tets := [(0, 2, 1, 3), (0, 2, 3, 4)]

theorem twoCert_check : twoCert.check = true := by decide +kernel

theorem twoCert_ftf : twoCert.ftfOK = true := by decide +kernel

theorem twoCert_piece : twoCert.piece = two := by
  simp only [Cert.piece, hullL, twoCert, twoCorners, two, cornerSet_cons, cornerSet_nil, toSp_lit,
    insert_empty_eq]
  push_cast
  rfl

/-- **the solid of two tetrapaks tiles space face to face** -/
theorem two_tiles : TilesFaceToFace two :=
  twoCert_piece ▸ Cert.tilesFaceToFace twoCert_check twoCert_ftf

end TetrapakFive
