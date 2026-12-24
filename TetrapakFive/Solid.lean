module

public import TetrapakFive.Periodic

@[expose] public section

/-!
# The five-tetrapak solid and its five pieces

* `five_iff`: the solid is the set of points satisfying seven linear inequalities (its seven facets).
* `five_union`: the solid is the union of the five pieces.
* `pieces_tetrapak`: every piece is an isometric copy of the tetrapak.
* `pieces_faceToFace`: two different pieces have disjoint interiors and meet in a common face (an extreme subset
  of each).
* `inQ`, `toSp_mem_five`: the Boolean membership test for rational points.
-/

namespace TetrapakFive

open Set MeasureTheory

/-- the corners of the five-tetrapak solid -/
def cornersP : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1], ![2, 0, 0]]

/-- the corners of the five pieces -/
def pieceL : Fin 5 → List Q3 := ![
  [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]],
  [![0, 0, 0], ![1, -1, -1], ![1, -1, 1], ![2, 0, 0]],
  [![0, 0, 0], ![1, -1, -1], ![1, 1, -1], ![2, 0, 0]],
  [![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![2, 0, 0]],
  [![0, 0, 0], ![1, 1, -1], ![1, 1, 1], ![2, 0, 0]]]

theorem five_eq_hullL : five = hullL cornersP := by
  simp only [hullL, cornersP, five, cornerSet_cons, cornerSet_nil, toSp_lit, insert_empty_eq]
  push_cast
  rfl

theorem pieces_eq_hullL (i : Fin 5) : pieces i = hullL (pieceL i) := by
  fin_cases i <;>
  · simp only [hullL, pieceL, pieces, piece1, piece2, piece3, piece4, piece5, cornerSet_cons, cornerSet_nil,
      toSp_lit, insert_empty_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    rfl

theorem tetrapak_eq_hullL : tetrapak = hullL (pieceL 0) := pieces_eq_hullL 0

/-- a point with barycentric coordinates `a, b, c, d` lies in the tetrahedron -/
theorem mem_hull4 {p0 p1 p2 p3 z : Space} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) (hz : z = a • p0 + b • p1 + c • p2 + d • p3) :
    z ∈ convexHull ℝ {p0, p1, p2, p3} := by
  have hC := convex_convexHull ℝ ({p0, p1, p2, p3} : Set Space)
  have m0 : p0 ∈ convexHull ℝ ({p0, p1, p2, p3} : Set Space) := subset_convexHull ℝ _ (by simp)
  have m1 : p1 ∈ convexHull ℝ ({p0, p1, p2, p3} : Set Space) := subset_convexHull ℝ _ (by simp)
  have m2 : p2 ∈ convexHull ℝ ({p0, p1, p2, p3} : Set Space) := subset_convexHull ℝ _ (by simp)
  have m3 : p3 ∈ convexHull ℝ ({p0, p1, p2, p3} : Set Space) := subset_convexHull ℝ _ (by simp)
  have := hC.sum_mem (t := Finset.univ) (w := ![a, b, c, d]) (z := ![p0, p1, p2, p3])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_four]; linarith)
    (by intro i _; fin_cases i <;> simpa)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
  rw [hz]
  convert this using 2

/-- the seven facet inequalities of the five-tetrapak solid -/
def InFive (x y z : ℝ) : Prop :=
  0 ≤ x + y ∧ 0 ≤ x - y ∧ 0 ≤ x + z ∧ x - y ≤ 2 ∧ x + y ≤ 2 ∧ x - z ≤ 2 ∧ x + z ≤ 2

theorem five_sub_ineq {z : Space} (hz : z ∈ five) : InFive (z 0) (z 1) (z 2) := by
  rw [five_eq_hullL] at hz
  have h1 := hull_le_of_corners (n := ![-1, -1, 0]) (h := 0) (by decide +kernel) z hz
  have h2 := hull_le_of_corners (n := ![-1, 1, 0]) (h := 0) (by decide +kernel) z hz
  have h3 := hull_le_of_corners (n := ![-1, 0, -1]) (h := 0) (by decide +kernel) z hz
  have h4 := hull_le_of_corners (n := ![1, -1, 0]) (h := 2) (by decide +kernel) z hz
  have h5 := hull_le_of_corners (n := ![1, 1, 0]) (h := 2) (by decide +kernel) z hz
  have h6 := hull_le_of_corners (n := ![1, 0, -1]) (h := 2) (by decide +kernel) z hz
  have h7 := hull_le_of_corners (n := ![1, 0, 1]) (h := 2) (by decide +kernel) z hz
  simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4 h5 h6 h7
  push_cast at h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem space_ext3 {u v : Space} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-- a point satisfying the seven inequalities lies in one of the five pieces -/
theorem ineq_sub_pieces {z : Space} (h : InFive (z 0) (z 1) (z 2)) : ∃ i, z ∈ pieces i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  by_cases c0 : z 0 ≤ z 2
  · refine ⟨0, mem_hull4 (a := 1 - z 0 / 2 - z 2 / 2) (b := (z 2 - z 0) / 2) (c := (z 0 - z 1) / 2)
      (d := (z 0 + z 1) / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by ring) ?_⟩
    apply space_ext3 <;> simp <;> ring
  have c0' : z 2 ≤ z 0 := le_of_not_ge c0
  by_cases c1 : 0 ≤ z 1 + z 2 <;> by_cases c2 : 0 ≤ z 1 - z 2
  · refine ⟨4, mem_hull4 (a := 1 - z 0 / 2 - z 1 / 2) (b := (z 1 - z 2) / 2) (c := (z 1 + z 2) / 2)
      (d := (z 0 - z 1) / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by ring) ?_⟩
    apply space_ext3 <;> simp <;> ring
  · refine ⟨3, mem_hull4 (a := 1 - z 0 / 2 - z 2 / 2) (b := (z 2 - z 1) / 2) (c := (z 1 + z 2) / 2)
      (d := (z 0 - z 2) / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by ring) ?_⟩
    apply space_ext3 <;> simp <;> ring
  · refine ⟨2, mem_hull4 (a := 1 - z 0 / 2 + z 2 / 2) (b := (-z 1 - z 2) / 2) (c := (z 1 - z 2) / 2)
      (d := (z 0 + z 2) / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by ring) ?_⟩
    apply space_ext3 <;> simp <;> ring
  · refine ⟨1, mem_hull4 (a := 1 - z 0 / 2 + z 1 / 2) (b := (-z 1 - z 2) / 2) (c := (-z 1 + z 2) / 2)
      (d := (z 0 + z 1) / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by ring) ?_⟩
    apply space_ext3 <;> simp <;> ring

theorem pieces_sub_five (i : Fin 5) : pieces i ⊆ five := by
  rw [pieces_eq_hullL, five_eq_hullL]
  apply convexHull_mono
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  revert v
  fin_cases i <;> decide +kernel

/-- **the solid is the union of the five pieces** -/
theorem five_union' : five = ⋃ i, pieces i := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨i, hi⟩ := ineq_sub_pieces (five_sub_ineq hz)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · exact iUnion_subset pieces_sub_five

/-- **the solid is the set of points satisfying the seven facet inequalities** -/
theorem five_iff (z : Space) : z ∈ five ↔ InFive (z 0) (z 1) (z 2) :=
  ⟨five_sub_ineq, fun h => by obtain ⟨i, hi⟩ := ineq_sub_pieces h; exact pieces_sub_five i hi⟩

/-- **the solid is a convex body** -/
theorem five_convexBody' : IsConvexBody five := by
  refine ⟨?_, convex_convexHull ℝ _, ?_⟩
  · rw [five_eq_hullL]; exact isCompact_hullL _
  · have c : ∀ i : Fin 3, Continuous fun z : Space => z i := fun i => by fun_prop
    have hopen : IsOpen {z : Space | 0 < z 0 + z 1 ∧ 0 < z 0 - z 1 ∧ 0 < z 0 + z 2 ∧ z 0 - z 1 < 2 ∧ z 0 + z 1 < 2 ∧
        z 0 - z 2 < 2 ∧ z 0 + z 2 < 2} := by
      refine (isOpen_lt continuous_const ((c 0).add (c 1))).inter ?_
      refine (isOpen_lt continuous_const ((c 0).sub (c 1))).inter ?_
      refine (isOpen_lt continuous_const ((c 0).add (c 2))).inter ?_
      refine (isOpen_lt ((c 0).sub (c 1)) continuous_const).inter ?_
      refine (isOpen_lt ((c 0).add (c 1)) continuous_const).inter ?_
      exact (isOpen_lt ((c 0).sub (c 2)) continuous_const).inter (isOpen_lt ((c 0).add (c 2)) continuous_const)
    refine ⟨!₂[1, 0, 0], interior_maximal ?_ hopen ?_⟩
    · rintro z ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact (five_iff z).mpr ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le⟩
    · simp only [mem_ofPred_eq]
      norm_num

/-- the Boolean membership test for rational points -/
def inQ (v : Q3) : Bool :=
  decide (0 ≤ v 0 + v 1) && decide (0 ≤ v 0 - v 1) && decide (0 ≤ v 0 + v 2) && decide (v 0 - v 1 ≤ 2) &&
    decide (v 0 + v 1 ≤ 2) && decide (v 0 - v 2 ≤ 2) && decide (v 0 + v 2 ≤ 2)

theorem toSp_mem_five (v : Q3) : toSp v ∈ five ↔ inQ v = true := by
  rw [five_iff]
  simp only [InFive, inQ, toSp_apply, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, by exact_mod_cast h3⟩, by exact_mod_cast h4⟩,
      by exact_mod_cast h5⟩, by exact_mod_cast h6⟩, by exact_mod_cast h7⟩
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4,
      by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7⟩

/-! ## The pieces are tetrapaks, glued face to face -/

/-- the motion without extra shift -/
noncomputable def Mot.mo (M : Mot) (h : M.ortho = true) : Space ≃ᵃⁱ[ℝ] Space := M.motion h 0

theorem Mot.mo_toSp (M : Mot) (h : M.ortho = true) (v : Q3) : M.mo h (toSp v) = toSp (M.apQ v) := by
  ext i
  simp only [Mot.mo, Mot.motion_apply, PiLp.add_apply, toSp_apply, Mot.linR_apply, Mot.apQ, PiLp.zero_apply,
    add_zero]
  push_cast; ring

theorem Mot.mo_hullL (M : Mot) (h : M.ortho = true) (L : List Q3) : M.mo h '' hullL L = hullL (L.map M.apQ) := by
  rw [hullL, image_hull, image_cornerSet (M.mo_toSp h), hullL]

/-- the motions carrying the tetrapak to the five pieces -/
def pieceMot : Fin 5 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩]

theorem pieceMot_ortho : ∀ i, (pieceMot i).ortho = true := by decide +kernel

theorem pieceMot_same : ∀ i, sameMembers ((pieceL 0).map (pieceMot i).apQ) (pieceL i) = true := by decide +kernel

/-- **every piece is a tetrapak** -/
theorem pieces_tetrapak' (i : Fin 5) : IsTetrapak (pieces i) := by
  refine ⟨(pieceMot i).mo (pieceMot_ortho i), ?_⟩
  rw [tetrapak_eq_hullL, Mot.mo_hullL, pieces_eq_hullL, hullL, hullL, cornerSet_eq_of_sameMembers (pieceMot_same i)]

/-- normals of the planes between the pieces -/
def pieceNormals : List Q3 := [![1, 0, -1], ![0, 1, 1], ![0, 1, -1], ![0, 1, 0], ![0, 0, 1], ![1, -1, -2], ![1, 1, -2], ![1, 0, -2]]

theorem pieces_touch : ∀ i j, i ≠ j → touchAny pieceNormals (pieceL i) (pieceL j) = true ∧
    sepAny pieceNormals (pieceL i) (pieceL j) = true := by decide +kernel

/-- **two different pieces have disjoint interiors and meet in a common face** -/
theorem pieces_faceToFace' (i j : Fin 5) (hij : i ≠ j) :
    Disjoint (interior (pieces i)) (interior (pieces j)) ∧ IsExtreme ℝ (pieces i) (pieces i ∩ pieces j) := by
  obtain ⟨h1, h2⟩ := pieces_touch i j hij
  rw [pieces_eq_hullL, pieces_eq_hullL]
  refine ⟨?_, (touchAny_sound h1).1⟩
  have hv := sepAny_sound (by decide +kernel) h2
  rw [disjoint_iff_inter_eq_empty, ← interior_inter]
  exact interior_eq_empty_of_null hv

/-- **the solid is a complex of five tetrapaks** -/
theorem five_complex' : IsTetrapakComplex 5 five :=
  ⟨pieces, five_union', pieces_tetrapak', pieces_faceToFace'⟩

end TetrapakFive
