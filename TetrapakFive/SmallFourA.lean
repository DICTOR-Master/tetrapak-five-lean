module

public import TetrapakFive.Periodic

@[expose] public section

/-!
# The first solid of four tetrapaks tiles space face to face

A periodic tiling with 6 copies in each period, given as a certificate (`Cert`) whose checks `Cert.check`
(a tiling) and `Cert.ftfOK` (face to face) are decided in the kernel. Written by `scripts/gen_small.py`.
-/

namespace TetrapakFive

open Set

/-- the corners -/
def fourACorners : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, -1], ![1, 1, 1], ![2, -2, 0], ![2, 0, 0]]

/-- the placed copies of one period -/
def fourAMots : Fin 6 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![2, -2, 2]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![1, 0, 0]], ![2, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![2, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]], ![0, -2, 2]⟩]

/-- normals of the separating and contact planes -/
def fourANormals : List Q3 :=
  [![3, 2, 1], ![1, -3, 3], ![1, -1, -3], ![3, 1, 3], ![1, 0, 0], ![0, 1, 0], ![3, 3, -1], ![2, 3, -1], ![0, 0, 1], ![2, -1, 3], ![3, 1, 1], ![1, 3, -1], ![1, -1, 3], ![1, 1, 0], ![0, 1, -1], ![1, 0, 1], ![1, -1, 0], ![1, 1, -2], ![2, -1, 1], ![1, -2, 1], ![2, 1, -1], ![1, 0, -1], ![1, 1, 2], ![1, 2, 1], ![0, 1, 1]]

/-- the period lattice -/
def fourABasis : Fin 3 → Q3 := ![![4, 0, 0], ![2, 2, 0], ![4, 2, 2]]

/-- **the certificate** -/
def fourACert : Cert where
  corners := fourACorners
  m := 6
  mot := fourAMots
  basis := fourABasis
  reach := 3
  normals := fourANormals
  tets := [(0, 5, 3, 1), (0, 5, 1, 4), (0, 5, 2, 4)]

theorem fourACert_check : fourACert.check = true := by decide +kernel

theorem fourACert_ftf : fourACert.ftfOK = true := by decide +kernel

theorem fourACert_piece : fourACert.piece = fourA := by
  simp only [Cert.piece, hullL, fourACert, fourACorners, fourA, cornerSet_cons, cornerSet_nil, toSp_lit,
    insert_empty_eq]
  push_cast
  rfl

/-- **the first solid of four tetrapaks tiles space face to face** -/
theorem fourA_tiles : TilesFaceToFace fourA :=
  fourACert_piece ▸ Cert.tilesFaceToFace fourACert_check fourACert_ftf

end TetrapakFive
