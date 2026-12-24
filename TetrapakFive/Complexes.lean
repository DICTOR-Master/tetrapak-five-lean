module

public import TetrapakFive.Complex

@[expose] public section

/-!
# The convex solids of two, three and four tetrapaks are complexes of tetrapaks

Written by `scripts/gen_complex.py`. For each solid: its cells, a motion carrying the tetrapak to each cell, the
proof that the cells cover the solid (cases along the planes of the cell faces inside the solid), and the Boolean
checks of `complex_of_checks`.
-/

namespace TetrapakFive

open Set

/-! ## `two` -/

/-- the corners of `two` -/
def twoHull : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]

theorem two_eq_hullL : two = hullL twoHull := by
  simp only [hullL, twoHull, two, cornerSet_cons, cornerSet_nil, toSp_lit, insert_empty_eq]
  push_cast
  rfl

/-- the cells of `two` -/
def twoCells : Fin 2 → List Q3 := ![
  [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]],
  [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]]

/-- the motions carrying the tetrapak to the cells -/
def twoCellMot : Fin 2 → Mot := ![
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1, 1, 1]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]], ![2, 0, 0]⟩]

/-- normals of the planes between the cells -/
def twoCellNormals : List Q3 := [![-3, 0, 3]]

theorem two_cell0 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2)) :
    z ∈ hullL (twoCells 0) := by
  show z ∈ hullL [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem two_cell1 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2)) :
    z ∈ hullL (twoCells 1) := by
  show z ∈ hullL [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem two_cover : two ⊆ ⋃ i, hullL (twoCells i) := by
  intro z hz
  rw [two_eq_hullL] at hz
  have f0 := hull_le_of_corners (n := ![-1, -1, 0]) (h := 0) (by decide +kernel) z hz
  have f1 := hull_le_of_corners (n := ![-1, 1, 0]) (h := 0) (by decide +kernel) z hz
  have f2 := hull_le_of_corners (n := ![0, -1, -1]) (h := 0) (by decide +kernel) z hz
  have f3 := hull_le_of_corners (n := ![0, 1, -1]) (h := 0) (by decide +kernel) z hz
  have f4 := hull_le_of_corners (n := ![1, 0, 1]) (h := 2) (by decide +kernel) z hz
  simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at f0 f1 f2 f3 f4
  push_cast at f0 f1 f2 f3 f4
  rcases le_total ((-1 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 : ℝ) * z 2) (0 : ℝ) with s0 | s0 <;>
  first
  | exact mem_iUnion.mpr ⟨0, two_cell0 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨1, two_cell1 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | (exfalso; linarith)

/-- **`two` is a complex of 2 tetrapaks** -/
theorem two_complex' : IsTetrapakComplex 2 two :=
  complex_of_checks twoHull two_eq_hullL twoCells twoCellMot twoCellNormals two_cover (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## `three` -/

/-- the corners of `three` -/
def threeHull : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, -1], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]

theorem three_eq_hullL : three = hullL threeHull := by
  simp only [hullL, threeHull, three, cornerSet_cons, cornerSet_nil, toSp_lit, insert_empty_eq]
  push_cast
  rfl

/-- the cells of `three` -/
def threeCells : Fin 3 → List Q3 := ![
  [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]],
  [![0, 0, 0], ![1, -1, -1], ![1, -1, 1], ![2, 0, 0]],
  [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]]

/-- the motions carrying the tetrapak to the cells -/
def threeCellMot : Fin 3 → Mot := ![
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1, 1, 1]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, -1, 0]], ![2, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]], ![2, 0, 0]⟩]

/-- normals of the planes between the cells -/
def threeCellNormals : List Q3 := [![-2, 1, 3], ![-3, 0, 3], ![0, -3, -3]]

theorem three_cell0 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2)) :
    z ∈ hullL (threeCells 0) := by
  show z ∈ hullL [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem three_cell1 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2)) :
    z ∈ hullL (threeCells 1) := by
  show z ∈ hullL [![0, 0, 0], ![1, -1, -1], ![1, -1, 1], ![2, 0, 0]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem three_cell2 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2)) :
    z ∈ hullL (threeCells 2) := by
  show z ∈ hullL [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem three_cover : three ⊆ ⋃ i, hullL (threeCells i) := by
  intro z hz
  rw [three_eq_hullL] at hz
  have f0 := hull_le_of_corners (n := ![-1, -1, 0]) (h := 0) (by decide +kernel) z hz
  have f1 := hull_le_of_corners (n := ![-1, 1, 0]) (h := 0) (by decide +kernel) z hz
  have f2 := hull_le_of_corners (n := ![0, 1, -1]) (h := 0) (by decide +kernel) z hz
  have f3 := hull_le_of_corners (n := ![1, 0, 1]) (h := 2) (by decide +kernel) z hz
  have f4 := hull_le_of_corners (n := ![1, -1, 0]) (h := 2) (by decide +kernel) z hz
  simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at f0 f1 f2 f3 f4
  push_cast at f0 f1 f2 f3 f4
  rcases le_total ((-1 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 : ℝ) * z 2) (0 : ℝ) with s0 | s0 <;>
  rcases le_total ((0 : ℝ) * z 0 + (1 : ℝ) * z 1 + (1 : ℝ) * z 2) (0 : ℝ) with s1 | s1 <;>
  first
  | exact mem_iUnion.mpr ⟨0, three_cell0 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨1, three_cell1 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨2, three_cell2 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | (exfalso; linarith)

/-- **`three` is a complex of 3 tetrapaks** -/
theorem three_complex' : IsTetrapakComplex 3 three :=
  complex_of_checks threeHull three_eq_hullL threeCells threeCellMot threeCellNormals three_cover (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## `fourA` -/

/-- the corners of `fourA` -/
def fourAHull : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, -1], ![1, 1, 1], ![2, -2, 0], ![2, 0, 0]]

theorem fourA_eq_hullL : fourA = hullL fourAHull := by
  simp only [hullL, fourAHull, fourA, cornerSet_cons, cornerSet_nil, toSp_lit, insert_empty_eq]
  push_cast
  rfl

/-- the cells of `fourA` -/
def fourACells : Fin 4 → List Q3 := ![
  [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]],
  [![0, 0, 0], ![1, -1, -1], ![1, -1, 1], ![2, 0, 0]],
  [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]],
  [![1, -1, -1], ![1, -1, 1], ![2, -2, 0], ![2, 0, 0]]]

/-- the motions carrying the tetrapak to the cells -/
def fourACellMot : Fin 4 → Mot := ![
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1, 1, 1]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, -1, 0]], ![2, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]], ![2, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![2, 0, 0]⟩]

/-- normals of the planes between the cells -/
def fourACellNormals : List Q3 := [![-2, 1, 3], ![-3, 0, 3], ![-3, 1, 1], ![0, -3, -3], ![-3, 3, 0], ![-2, 3, 1]]

theorem fourA_cell0 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2)) :
    z ∈ hullL (fourACells 0) := by
  show z ∈ hullL [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem fourA_cell1 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2)) :
    z ∈ hullL (fourACells 1) := by
  show z ∈ hullL [![0, 0, 0], ![1, -1, -1], ![1, -1, 1], ![2, 0, 0]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem fourA_cell2 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2)) :
    z ∈ hullL (fourACells 2) := by
  show z ∈ hullL [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem fourA_cell3 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((-1 : ℝ) + (1 / 2 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2)) :
    z ∈ hullL (fourACells 3) := by
  show z ∈ hullL [![1, -1, -1], ![1, -1, 1], ![2, -2, 0], ![2, 0, 0]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem fourA_cover : fourA ⊆ ⋃ i, hullL (fourACells i) := by
  intro z hz
  rw [fourA_eq_hullL] at hz
  have f0 := hull_le_of_corners (n := ![-1, -1, 0]) (h := 0) (by decide +kernel) z hz
  have f1 := hull_le_of_corners (n := ![-1, 1, 0]) (h := 0) (by decide +kernel) z hz
  have f2 := hull_le_of_corners (n := ![0, 1, -1]) (h := 0) (by decide +kernel) z hz
  have f3 := hull_le_of_corners (n := ![1, 0, 1]) (h := 2) (by decide +kernel) z hz
  have f4 := hull_le_of_corners (n := ![1, 0, -1]) (h := 2) (by decide +kernel) z hz
  simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at f0 f1 f2 f3 f4
  push_cast at f0 f1 f2 f3 f4
  rcases le_total ((-1 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 : ℝ) * z 2) (0 : ℝ) with s0 | s0 <;>
  rcases le_total ((0 : ℝ) * z 0 + (1 : ℝ) * z 1 + (1 : ℝ) * z 2) (0 : ℝ) with s1 | s1 <;>
  rcases le_total ((-1 : ℝ) * z 0 + (1 : ℝ) * z 1 + (0 : ℝ) * z 2) (-2 : ℝ) with s2 | s2 <;>
  first
  | exact mem_iUnion.mpr ⟨0, fourA_cell0 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨1, fourA_cell1 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨2, fourA_cell2 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨3, fourA_cell3 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | (exfalso; linarith)

/-- **`fourA` is a complex of 4 tetrapaks** -/
theorem fourA_complex' : IsTetrapakComplex 4 fourA :=
  complex_of_checks fourAHull fourA_eq_hullL fourACells fourACellMot fourACellNormals fourA_cover (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## `fourB` -/

/-- the corners of `fourB` -/
def fourBHull : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0], ![2, 0, 2]]

theorem fourB_eq_hullL : fourB = hullL fourBHull := by
  simp only [hullL, fourBHull, fourB, cornerSet_cons, cornerSet_nil, toSp_lit, insert_empty_eq]
  push_cast
  rfl

/-- the cells of `fourB` -/
def fourBCells : Fin 4 → List Q3 := ![
  [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]],
  [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]],
  [![0, 0, 2], ![1, -1, 1], ![1, 1, 1], ![2, 0, 2]],
  [![1, -1, 1], ![1, 1, 1], ![2, 0, 0], ![2, 0, 2]]]

/-- the motions carrying the tetrapak to the cells -/
def fourBCellMot : Fin 4 → Mot := ![
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1, 1, 1]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]], ![2, 0, 0]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![2, 0, 2]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1, 1, 1]⟩]

/-- normals of the planes between the cells -/
def fourBCellNormals : List Q3 := [![-3, 0, 3], ![-3, 0, -3], ![-3, 0, -2], ![-2, 0, -3]]

theorem fourB_cell0 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2)) :
    z ∈ hullL (fourBCells 0) := by
  show z ∈ hullL [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem fourB_cell1 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (0 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h3 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2)) :
    z ∈ hullL (fourBCells 1) := by
  show z ∈ hullL [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem fourB_cell2 (z : Space) (h0 : 0 ≤ ((0 : ℝ) + (-1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2))
    (h1 : 0 ≤ ((1 : ℝ) + (0 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h2 : 0 ≤ ((1 : ℝ) + (0 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h3 : 0 ≤ ((-1 : ℝ) + (1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2)) :
    z ∈ hullL (fourBCells 2) := by
  show z ∈ hullL [![0, 0, 2], ![1, -1, 1], ![1, 1, 1], ![2, 0, 2]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem fourB_cell3 (z : Space) (h0 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (-1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h1 : 0 ≤ ((1 : ℝ) + (-1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 + (0 : ℝ) * z 2))
    (h2 : 0 ≤ ((0 : ℝ) + (1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (-1 / 2 : ℝ) * z 2))
    (h3 : 0 ≤ ((-1 : ℝ) + (1 / 2 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2)) :
    z ∈ hullL (fourBCells 3) := by
  show z ∈ hullL [![1, -1, 1], ![1, 1, 1], ![2, 0, 0], ![2, 0, 2]]
  rw [hullL_four]
  refine mem_hull4 h0 h1 h2 h3 (by ring) ?_
  apply space_ext3 <;> first | (simp; done) | (simp; ring)

theorem fourB_cover : fourB ⊆ ⋃ i, hullL (fourBCells i) := by
  intro z hz
  rw [fourB_eq_hullL] at hz
  have f0 := hull_le_of_corners (n := ![-1, -1, 0]) (h := 0) (by decide +kernel) z hz
  have f1 := hull_le_of_corners (n := ![-1, 1, 0]) (h := 0) (by decide +kernel) z hz
  have f2 := hull_le_of_corners (n := ![0, -1, -1]) (h := 0) (by decide +kernel) z hz
  have f3 := hull_le_of_corners (n := ![0, 1, -1]) (h := 0) (by decide +kernel) z hz
  have f4 := hull_le_of_corners (n := ![0, -1, 1]) (h := 2) (by decide +kernel) z hz
  have f5 := hull_le_of_corners (n := ![0, 1, 1]) (h := 2) (by decide +kernel) z hz
  have f6 := hull_le_of_corners (n := ![1, -1, 0]) (h := 2) (by decide +kernel) z hz
  have f7 := hull_le_of_corners (n := ![1, 1, 0]) (h := 2) (by decide +kernel) z hz
  simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at f0 f1 f2 f3 f4 f5 f6 f7
  push_cast at f0 f1 f2 f3 f4 f5 f6 f7
  rcases le_total ((-1 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 : ℝ) * z 2) (0 : ℝ) with s0 | s0 <;>
  rcases le_total ((1 : ℝ) * z 0 + (0 : ℝ) * z 1 + (1 : ℝ) * z 2) (2 : ℝ) with s1 | s1 <;>
  first
  | exact mem_iUnion.mpr ⟨0, fourB_cell0 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨1, fourB_cell1 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨2, fourB_cell2 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | exact mem_iUnion.mpr ⟨3, fourB_cell3 z (by linarith) (by linarith) (by linarith) (by linarith)⟩
  | (exfalso; linarith)

/-- **`fourB` is a complex of 4 tetrapaks** -/
theorem fourB_complex' : IsTetrapakComplex 4 fourB :=
  complex_of_checks fourBHull fourB_eq_hullL fourBCells fourBCellMot fourBCellNormals fourB_cover (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end TetrapakFive
