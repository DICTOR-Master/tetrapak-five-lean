module

public import TetrapakFive.Periodic

@[expose] public section

/-!
# The tetrapak tiles space face to face

A periodic tiling with 6 copies in each period, given as a certificate (`Cert`) whose checks `Cert.check`
(a tiling) and `Cert.ftfOK` (face to face) are decided in the kernel. Written by `scripts/gen_small.py`.
-/

namespace TetrapakFive

open Set

/-- the corners -/
def oneCorners : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]]

/-- the placed copies of one period -/
def oneMots : Fin 6 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![1, -1, 1]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![-1, 0, 0]], ![1, -1, 1]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩]

/-- normals of the separating and contact planes -/
def oneNormals : List Q3 :=
  [![3, 2, 0], ![3, -3, -1], ![1, -1, 3], ![1, 3, 1], ![3, 2, -3], ![3, -1, 3], ![2, 3, 3], ![0, 1, -1], ![1, 1, 0], ![1, -1, 0], ![1, 0, -1], ![1, 0, 1], ![0, 1, 1], ![3, -1, 1], ![1, -1, -3], ![1, -3, 1], ![3, 0, -1], ![3, 2, 1], ![3, 2, -1], ![3, -1, 2], ![3, -1, -2], ![2, 3, 1], ![2, 3, -1], ![2, 1, 3], ![2, 1, -3], ![2, -1, 3], ![2, -1, -3], ![2, -3, 1], ![2, -3, -1], ![0, 1, 0], ![0, 0, 1]]

/-- the period lattice -/
def oneBasis : Fin 3 → Q3 := ![![2, 0, 0], ![0, 2, 0], ![1, 1, 1]]

/-- **the certificate** -/
def oneCert : Cert where
  corners := oneCorners
  m := 6
  mot := oneMots
  basis := oneBasis
  reach := 2
  normals := oneNormals
  tets := [(0, 3, 1, 2)]

theorem oneCert_check : oneCert.check = true := by decide +kernel

theorem oneCert_ftf : oneCert.ftfOK = true := by decide +kernel

theorem oneCert_piece : oneCert.piece = tetrapak := by
  simp only [Cert.piece, hullL, oneCert, oneCorners, tetrapak, cornerSet_cons, cornerSet_nil, toSp_lit,
    insert_empty_eq]
  push_cast
  rfl

/-- **the tetrapak tiles space face to face** -/
theorem one_tiles : TilesFaceToFace tetrapak :=
  oneCert_piece ▸ Cert.tilesFaceToFace oneCert_check oneCert_ftf

end TetrapakFive
