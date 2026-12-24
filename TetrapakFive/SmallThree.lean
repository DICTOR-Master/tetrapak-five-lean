module

public import TetrapakFive.Periodic

@[expose] public section

/-!
# The solid of three tetrapaks tiles space face to face

A periodic tiling with 2 copies in each period, given as a certificate (`Cert`) whose checks `Cert.check`
(a tiling) and `Cert.ftfOK` (face to face) are decided in the kernel. Written by `scripts/gen_small.py`.
-/

namespace TetrapakFive

open Set

/-- the corners -/
def threeCorners : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, -1], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]

/-- the placed copies of one period -/
def threeMots : Fin 2 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![1, -1, 1]⟩]

/-- normals of the separating and contact planes -/
def threeNormals : List Q3 :=
  [![3, 2, 0], ![3, -3, 1], ![2, -1, 3], ![1, 0, -1], ![2, 3, -1], ![0, 1, 1], ![1, 1, 1], ![1, -1, 0], ![3, 3, -1], ![3, 2, 1], ![3, 1, 1], ![3, -1, -3], ![1, 3, -1], ![1, 1, 0], ![0, 1, 0], ![0, 1, -1], ![2, -1, 1], ![1, -2, 1], ![1, 0, 1]]

/-- the period lattice -/
def threeBasis : Fin 3 → Q3 := ![![2, 0, 0], ![0, 2, 0], ![1, 1, 1]]

/-- **the certificate** -/
def threeCert : Cert where
  corners := threeCorners
  m := 2
  mot := threeMots
  basis := threeBasis
  reach := 3
  normals := threeNormals
  tets := [(0, 3, 1, 4), (0, 3, 4, 5), (0, 5, 2, 3)]

theorem threeCert_check : threeCert.check = true := by decide +kernel

theorem threeCert_ftf : threeCert.ftfOK = true := by decide +kernel

theorem threeCert_piece : threeCert.piece = three := by
  simp only [Cert.piece, hullL, threeCert, threeCorners, three, cornerSet_cons, cornerSet_nil, toSp_lit,
    insert_empty_eq]
  push_cast
  rfl

/-- **the solid of three tetrapaks tiles space face to face** -/
theorem three_tiles : TilesFaceToFace three :=
  threeCert_piece ▸ Cert.tilesFaceToFace threeCert_check threeCert_ftf

end TetrapakFive
