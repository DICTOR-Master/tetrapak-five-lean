module

public import TetrapakFive.Periodic

@[expose] public section

/-!
# The certificate of the tiling of `five` and its separation checks (assembled in `FiveTiles.lean`)

A periodic tiling by 6 copies of `five` in each period (mirror images included), given as a certificate (`Cert`)
whose check `Cert.check` is decided in the kernel; `Cert.tiles` makes it a tiling of space. By Theorem 1
(`five_not_tilesFaceToFace`) no tiling by copies of `five` is face to face, this one included.
Found by an exact cover search of the cells of the tetrapak tiling (scripts/five_tile.py); written by
scripts/gen_five_tiling.py.
-/

namespace TetrapakFive

open Set

/-- the corners of `five` -/
def fiveTCorners : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1], ![2, 0, 0]]

/-- the placed copies of one period -/
def fiveTMots : Fin 6 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![-6, -8, 4]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![-2, -6, 6]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]], ![-6, -8, 4]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, -1]], ![-6, -8, 6]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![-6, -8, 2]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![-1, 0, 0]], ![-5, -9, 3]⟩]

/-- normals of the separating planes -/
def fiveTNormals : List Q3 :=
  [![1, 0, 1], ![1, 1, 0], ![0, 1, 1], ![0, 1, -1], ![1, 0, -1], ![1, -1, 0]]

/-- the period lattice -/
def fiveTBasis : Fin 3 → Q3 := ![![2, 2, 0], ![1, 1, 5], ![1, -1, 5]]

/-- **the certificate** -/
def fiveTCert : Cert where
  corners := fiveTCorners
  m := 6
  mot := fiveTMots
  basis := fiveTBasis
  reach := 3
  normals := fiveTNormals
  tets := [(0, 3, 1, 5), (0, 3, 5, 6), (0, 6, 2, 3), (0, 6, 2, 4), (0, 6, 4, 5)]

theorem fiveT_base : (fiveTCert.orthoOK && fiveTCert.normalsOK && fiveTCert.detOK && fiveTCert.reachOK &&
    fiveTCert.tetsIdxOK && fiveTCert.tetSepOK && fiveTCert.volOK) = true := by decide +kernel

/-- the separation check of copy `i` against copy `j` (one entry of `Cert.sepRow`) -/
def fiveTSep (i j : Fin fiveTCert.m) : Bool :=
  (rng fiveTCert.reach).all fun a => (rng fiveTCert.reach).all fun b => (rng fiveTCert.reach).all fun d =>
    (i == j && a == 0 && b == 0 && d == 0) ||
      sepAny fiveTCert.normals (fiveTCert.copyL i) (shiftL (fiveTCert.latQ ![a, b, d]) (fiveTCert.copyL j))

theorem fiveT_0_0 : fiveTSep ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel
theorem fiveT_0_1 : fiveTSep ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel
theorem fiveT_0_2 : fiveTSep ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel
theorem fiveT_0_3 : fiveTSep ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel
theorem fiveT_0_4 : fiveTSep ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel
theorem fiveT_0_5 : fiveTSep ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel
theorem fiveT_1_0 : fiveTSep ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel
theorem fiveT_1_1 : fiveTSep ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel
theorem fiveT_1_2 : fiveTSep ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel
theorem fiveT_1_3 : fiveTSep ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel
theorem fiveT_1_4 : fiveTSep ⟨1, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel
theorem fiveT_1_5 : fiveTSep ⟨1, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel
theorem fiveT_2_0 : fiveTSep ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel
theorem fiveT_2_1 : fiveTSep ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel
theorem fiveT_2_2 : fiveTSep ⟨2, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel
theorem fiveT_2_3 : fiveTSep ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel
theorem fiveT_2_4 : fiveTSep ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel
theorem fiveT_2_5 : fiveTSep ⟨2, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel
theorem fiveT_3_0 : fiveTSep ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel
theorem fiveT_3_1 : fiveTSep ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel
theorem fiveT_3_2 : fiveTSep ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel
theorem fiveT_3_3 : fiveTSep ⟨3, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel
theorem fiveT_3_4 : fiveTSep ⟨3, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel
theorem fiveT_3_5 : fiveTSep ⟨3, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel
theorem fiveT_4_0 : fiveTSep ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel
theorem fiveT_4_1 : fiveTSep ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel
theorem fiveT_4_2 : fiveTSep ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel
theorem fiveT_4_3 : fiveTSep ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel
theorem fiveT_4_4 : fiveTSep ⟨4, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel
theorem fiveT_4_5 : fiveTSep ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel
theorem fiveT_5_0 : fiveTSep ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel
theorem fiveT_5_1 : fiveTSep ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel
theorem fiveT_5_2 : fiveTSep ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel
theorem fiveT_5_3 : fiveTSep ⟨5, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel
theorem fiveT_5_4 : fiveTSep ⟨5, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel
theorem fiveT_5_5 : fiveTSep ⟨5, by decide⟩ ⟨5, by decide⟩ = true := by decide +kernel
end TetrapakFive
