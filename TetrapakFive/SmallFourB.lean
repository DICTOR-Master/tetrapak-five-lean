module

public import TetrapakFive.Periodic

@[expose] public section

/-!
# The second solid of four tetrapaks (the octahedron) tiles space face to face

A periodic tiling with 3 copies in each period, given as a certificate (`Cert`) whose checks `Cert.check`
(a tiling) and `Cert.ftfOK` (face to face) are decided in the kernel. Written by `scripts/gen_small.py`.
-/

namespace TetrapakFive

open Set

/-- the corners -/
def fourBCorners : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0], ![2, 0, 2]]

/-- the placed copies of one period -/
def fourBMots : Fin 3 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, -2, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![0, -2, 2]⟩]

/-- normals of the separating and contact planes -/
def fourBNormals : List Q3 :=
  [![2, 3, 3], ![3, -3, 1], ![3, 1, -3], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, -1], ![3, -1, -3], ![1, 1, 0], ![1, -1, 0], ![1, 0, -1], ![1, 0, 1], ![0, 1, 1]]

/-- the period lattice -/
def fourBBasis : Fin 3 → Q3 := ![![2, 0, 0], ![0, 2, 0], ![2, 2, 2]]

/-- **the certificate** -/
def fourBCert : Cert where
  corners := fourBCorners
  m := 3
  mot := fourBMots
  basis := fourBBasis
  reach := 2
  normals := fourBNormals
  tets := [(0, 5, 1, 2), (0, 5, 1, 3), (0, 5, 2, 4), (0, 5, 3, 4)]

theorem fourBCert_check : fourBCert.check = true := by decide +kernel

theorem fourBCert_ftf : fourBCert.ftfOK = true := by decide +kernel

theorem fourBCert_piece : fourBCert.piece = fourB := by
  simp only [Cert.piece, hullL, fourBCert, fourBCorners, fourB, cornerSet_cons, cornerSet_nil, toSp_lit,
    insert_empty_eq]
  push_cast
  rfl

/-- **the second solid of four tetrapaks (the octahedron) tiles space face to face** -/
theorem fourB_tiles : TilesFaceToFace fourB :=
  fourBCert_piece ▸ Cert.tilesFaceToFace fourBCert_check fourBCert_ftf

end TetrapakFive
