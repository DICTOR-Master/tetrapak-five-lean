module

public import TetrapakFive.Solid

@[expose] public section

/-!
# Complexes of tetrapaks

`complex_of_checks`: a solid that is covered by tetrahedra `hullL (L i)` contained in it, each the image of the
tetrapak under an orthogonal rational motion, any two with a separating plane that carries a common face of
both, is a complex of tetrapaks (`IsTetrapakComplex`). `inHull2`: a Boolean test that a rational point is a
corner or a midpoint of two corners of a hull.
-/

namespace TetrapakFive

open Set MeasureTheory

/-- the point `q` is one of the points of `L` or a midpoint of two of them -/
def inHull2 (L : List Q3) (q : Q3) : Bool :=
  L.any fun a => L.any fun b => decide (q = fun i => (a i + b i) / 2)

theorem inHull2_sound {L : List Q3} {q : Q3} (h : inHull2 L q = true) : toSp q ∈ hullL L := by
  simp only [inHull2, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  have hm := convex_convexHull ℝ (cornerSet L) (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)
    (subset_convexHull ℝ _ ⟨b, hb, rfl⟩) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have e : toSp (fun i => (a i + b i) / 2) = (1 / 2 : ℝ) • toSp a + (1 / 2 : ℝ) • toSp b := by
    ext i
    simp only [toSp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [e]
  exact hm

theorem hullL_sub_of_inHull2 {L K : List Q3} (h : K.all (inHull2 L) = true) : hullL K ⊆ hullL L := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  exact inHull2_sound (List.all_eq_true.mp h v hv)

/-- **a solid cut into tetrapaks**: from the Boolean checks -/
theorem complex_of_checks {m : ℕ} {X : Set Space} (C : List Q3) (hX : X = hullL C) (L : Fin m → List Q3)
    (M : Fin m → Mot) (ns : List Q3) (hcov : X ⊆ ⋃ i, hullL (L i)) (hsub : ∀ i, (L i).all (inHull2 C) = true)
    (ho : ∀ i, (M i).ortho = true) (hs : ∀ i, sameMembers ((pieceL 0).map (M i).apQ) (L i) = true)
    (hnz : ns.all nz = true)
    (ht : ∀ i j, i ≠ j → touchAny ns (L i) (L j) = true ∧ sepAny ns (L i) (L j) = true) :
    IsTetrapakComplex m X := by
  refine ⟨fun i => hullL (L i), Subset.antisymm hcov (iUnion_subset fun i => ?_), fun i => ?_, fun i j hij => ?_⟩
  · rw [hX]; exact hullL_sub_of_inHull2 (hsub i)
  · refine ⟨(M i).mo (ho i), ?_⟩
    rw [tetrapak_eq_hullL, Mot.mo_hullL]
    simp only [hullL]
    rw [cornerSet_eq_of_sameMembers (hs i)]
  · obtain ⟨h1, h2⟩ := ht i j hij
    refine ⟨?_, (touchAny_sound h1).1⟩
    rw [disjoint_iff_inter_eq_empty, ← interior_inter]
    exact interior_eq_empty_of_null (sepAny_sound hnz h2)

end TetrapakFive
