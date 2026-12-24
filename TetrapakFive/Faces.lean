module

public import TetrapakFive.Cert

@[expose] public section

/-!
# Faces of hulls and face-to-face contact

* `hull_inter_level_le`: if a rational functional is at most `h` on the corners `U`, the hull meets the plane at
  level `h` exactly in the hull of the corners at that level.
* `isExtreme_level_le`: that set is an extreme subset (a face) of the hull.
* `touchAny`: a Boolean test for two corner lists: a plane that strictly separates the hulls, or a plane that
  weakly separates them and carries the same corners of both. `touchAny_sound`: then the hulls meet in a set that
  is an extreme subset of each.
* `isExtreme_image`: extreme subsets are carried to extreme subsets by an isometry.
-/

namespace TetrapakFive

open Set

/-- the corners of `U` at level `h` of the functional `n` -/
def atLevel (n : Q3) (h : ℚ) (U : List Q3) : List Q3 := U.filter fun u => dotQ n u == h

theorem hull_le_of_corners {n : Q3} {U : List Q3} {h : ℚ} (hU : ∀ u ∈ U, dotQ n u ≤ h) :
    ∀ z ∈ hullL U, lin n z ≤ h := by
  intro z hz
  have hs : hullL U ⊆ {x | lin n x ≤ (h : ℝ)} :=
    convexHull_min (by rintro _ ⟨u, hu, rfl⟩; simp only [mem_ofPred_eq, lin_toSp]; exact_mod_cast hU u hu)
      (convex_halfSpace_le (lin_isLinear n) _)
  exact hs hz

theorem hull_ge_of_corners {n : Q3} {U : List Q3} {h : ℚ} (hU : ∀ u ∈ U, h ≤ dotQ n u) :
    ∀ z ∈ hullL U, (h : ℝ) ≤ lin n z := by
  intro z hz
  have hs : hullL U ⊆ {x | (h : ℝ) ≤ lin n x} :=
    convexHull_min (by rintro _ ⟨u, hu, rfl⟩; simp only [mem_ofPred_eq, lin_toSp]; exact_mod_cast hU u hu)
      (convex_halfSpace_ge (lin_isLinear n) _)
  exact hs hz

theorem lin_comb (n : Q3) (a b : ℝ) (x y : Space) : lin n (a • x + b • y) = a * lin n x + b * lin n y := by
  simp only [lin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem combo_le {a b X Y h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hX : X ≤ h) (hY : Y ≤ h) :
    a * X + b * Y ≤ h := by
  have h1 := mul_le_mul_of_nonneg_left hX ha
  have h2 := mul_le_mul_of_nonneg_left hY hb
  have e : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
  linarith

theorem combo_ge {a b X Y h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hX : h ≤ X) (hY : h ≤ Y) :
    h ≤ a * X + b * Y := by
  have h1 := mul_le_mul_of_nonneg_left hX ha
  have h2 := mul_le_mul_of_nonneg_left hY hb
  have e : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
  linarith

theorem combo_eq_left {a b X Y h : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) (hX : X ≤ h) (hY : Y ≤ h)
    (he : a * X + b * Y = h) : X = h := by
  by_contra hne
  have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hX hne) ha
  have h2 := mul_le_mul_of_nonneg_left hY hb
  have e : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
  linarith

theorem combo_eq_left_ge {a b X Y h : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) (hX : h ≤ X) (hY : h ≤ Y)
    (he : a * X + b * Y = h) : X = h := by
  by_contra hne
  have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hX (Ne.symm hne)) ha
  have h2 := mul_le_mul_of_nonneg_left hY hb
  have e : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
  linarith

theorem atLevel_sub (n : Q3) (h : ℚ) (U : List Q3) : hullL (atLevel n h U) ⊆ hullL U :=
  convexHull_mono (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, (List.mem_filter.mp hu).1, rfl⟩)

theorem atLevel_level (n : Q3) (h : ℚ) (U : List Q3) : ∀ z ∈ hullL (atLevel n h U), lin n z = h := by
  intro z hz
  have h1 : ∀ u ∈ atLevel n h U, dotQ n u ≤ h := fun u hu => le_of_eq (by simpa using (List.mem_filter.mp hu).2)
  have h2 : ∀ u ∈ atLevel n h U, h ≤ dotQ n u := fun u hu => ge_of_eq (by simpa using (List.mem_filter.mp hu).2)
  exact le_antisymm (hull_le_of_corners h1 z hz) (hull_ge_of_corners h2 z hz)

/-- a hull below the level `h` meets the plane at level `h` in the hull of its corners at that level -/
theorem hull_inter_level_le {n : Q3} {U : List Q3} {h : ℚ} (hU : ∀ u ∈ U, dotQ n u ≤ h) :
    hullL U ∩ {z | lin n z = (h : ℝ)} = hullL (atLevel n h U) := by
  apply Subset.antisymm
  · have hc : Convex ℝ {z : Space | lin n z ≤ (h : ℝ) ∧ (lin n z = (h : ℝ) → z ∈ hullL (atLevel n h U))} := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      refine ⟨by rw [lin_comb]; exact combo_le ha hb hab hx1 hy1, fun he => ?_⟩
      rw [lin_comb] at he
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        subst ha0; subst hb1
        simp only [zero_smul, one_smul, zero_add]
        exact hy2 (by linarith)
      rcases eq_or_lt_of_le hb with hb0 | hb0
      · have ha1 : a = 1 := by linarith
        subst hb0; subst ha1
        simp only [zero_smul, one_smul, add_zero]
        exact hx2 (by linarith)
      have ex : lin n x = h := combo_eq_left ha0 hb hab hx1 hy1 he
      have ey : lin n y = h := combo_eq_left hb0 ha (by linarith) hy1 hx1 (by linarith)
      exact convex_convexHull ℝ _ (hx2 ex) (hy2 ey) ha hb hab
    have hs : hullL U ⊆ {z : Space | lin n z ≤ (h : ℝ) ∧ (lin n z = (h : ℝ) → z ∈ hullL (atLevel n h U))} := by
      apply convexHull_min _ hc
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨by rw [lin_toSp]; exact_mod_cast hU u hu, fun he => subset_convexHull ℝ _ ⟨u, ?_, rfl⟩⟩
      rw [lin_toSp] at he
      exact List.mem_filter.mpr ⟨hu, by simpa using (by exact_mod_cast he : dotQ n u = h)⟩
    rintro z ⟨hz, hl⟩
    exact (hs hz).2 hl
  · intro z hz
    exact ⟨atLevel_sub n h U hz, atLevel_level n h U z hz⟩

/-- a hull above the level `h` meets the plane at level `h` in the hull of its corners at that level -/
theorem hull_inter_level_ge {n : Q3} {U : List Q3} {h : ℚ} (hU : ∀ u ∈ U, h ≤ dotQ n u) :
    hullL U ∩ {z | lin n z = (h : ℝ)} = hullL (atLevel n h U) := by
  apply Subset.antisymm
  · have hc : Convex ℝ {z : Space | (h : ℝ) ≤ lin n z ∧ (lin n z = (h : ℝ) → z ∈ hullL (atLevel n h U))} := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      refine ⟨by rw [lin_comb]; exact combo_ge ha hb hab hx1 hy1, fun he => ?_⟩
      rw [lin_comb] at he
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        subst ha0; subst hb1
        simp only [zero_smul, one_smul, zero_add]
        exact hy2 (by linarith)
      rcases eq_or_lt_of_le hb with hb0 | hb0
      · have ha1 : a = 1 := by linarith
        subst hb0; subst ha1
        simp only [zero_smul, one_smul, add_zero]
        exact hx2 (by linarith)
      have ex : lin n x = h := combo_eq_left_ge ha0 hb hab hx1 hy1 he
      have ey : lin n y = h := combo_eq_left_ge hb0 ha (by linarith) hy1 hx1 (by linarith)
      exact convex_convexHull ℝ _ (hx2 ex) (hy2 ey) ha hb hab
    have hs : hullL U ⊆ {z : Space | (h : ℝ) ≤ lin n z ∧ (lin n z = (h : ℝ) → z ∈ hullL (atLevel n h U))} := by
      apply convexHull_min _ hc
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨by rw [lin_toSp]; exact_mod_cast hU u hu, fun he => subset_convexHull ℝ _ ⟨u, ?_, rfl⟩⟩
      rw [lin_toSp] at he
      exact List.mem_filter.mpr ⟨hu, by simpa using (by exact_mod_cast he : dotQ n u = h)⟩
    rintro z ⟨hz, hl⟩
    exact (hs hz).2 hl
  · intro z hz
    exact ⟨atLevel_sub n h U hz, atLevel_level n h U z hz⟩

/-- the part of a set at the top level of a linear functional is an extreme subset -/
theorem isExtreme_level_le {A : Set Space} {n : Q3} {h : ℝ} (hA : ∀ z ∈ A, lin n z ≤ h) :
    IsExtreme ℝ A (A ∩ {z | lin n z = h}) := by
  refine ⟨inter_subset_left, ?_⟩
  rintro x hx y hy z ⟨_, hz⟩ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hx, ?_⟩
  simp only [mem_ofPred_eq] at hz ⊢
  rw [lin_comb] at hz
  exact combo_eq_left ha hb.le hab (hA x hx) (hA y hy) hz

/-- the part of a set at the bottom level of a linear functional is an extreme subset -/
theorem isExtreme_level_ge {A : Set Space} {n : Q3} {h : ℝ} (hA : ∀ z ∈ A, h ≤ lin n z) :
    IsExtreme ℝ A (A ∩ {z | lin n z = h}) := by
  refine ⟨inter_subset_left, ?_⟩
  rintro x hx y hy z ⟨_, hz⟩ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hx, ?_⟩
  simp only [mem_ofPred_eq] at hz ⊢
  rw [lin_comb] at hz
  exact combo_eq_left_ge ha hb.le hab (hA x hx) (hA y hy) hz

theorem isExtreme_empty (A : Set Space) : IsExtreme ℝ A ∅ :=
  ⟨empty_subset _, fun _ _ _ _ _ hz => absurd hz (notMem_empty _)⟩

/-- an isometry carries extreme subsets to extreme subsets -/
theorem isExtreme_image {A B : Set Space} (h : IsExtreme ℝ A B) (e : Space ≃ᵃⁱ[ℝ] Space) :
    IsExtreme ℝ (e '' A) (e '' B) := by
  refine ⟨image_mono h.subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
  have him : e.toAffineEquiv.toAffineMap '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    image_openSegment ℝ e.toAffineEquiv.toAffineMap x y
  rw [← him] at hseg
  obtain ⟨w, hw, hwz⟩ := hseg
  have : w = z := e.injective hwz
  subst this
  exact ⟨x, h.left_mem_of_mem_openSegment hx hy hz hw, rfl⟩

/-! ## The Boolean contact test -/

/-- the two lists have the same members -/
def sameMembers (A B : List Q3) : Bool := A.all (fun a => B.contains a) && B.all (fun b => A.contains b)

theorem cornerSet_eq_of_sameMembers {A B : List Q3} (h : sameMembers A B = true) : cornerSet A = cornerSet B := by
  simp only [sameMembers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, h.1 v hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, h.2 v hv, rfl⟩

/-- the functional `n` is strictly smaller on `U` than on `W` -/
def strictN (n : Q3) (U W : List Q3) : Bool := decide (hiL (dotQ n) U < loL (dotQ n) W)

/-- the functional `n` is at most `h` on `U` and at least `h` on `W`, and the corners of `U` and of `W` at
level `h` are the same points -/
def touchN (n : Q3) (U W : List Q3) : Bool :=
  decide (hiL (dotQ n) U ≤ loL (dotQ n) W) &&
    sameMembers (atLevel n (hiL (dotQ n) U) U) (atLevel n (hiL (dotQ n) U) W) &&
    decide (hiL (dotQ n) U = loL (dotQ n) W)

/-- one of the normals shows that the hulls of `U` and `W` are disjoint or meet in a common face -/
def touchAny (ns : List Q3) (U W : List Q3) : Bool :=
  ns.any fun n => strictN n U W || strictN n W U || touchN n U W || touchN n W U

theorem strictN_sound {n : Q3} {U W : List Q3} (h : strictN n U W = true) : hullL U ∩ hullL W = ∅ := by
  simp only [strictN, decide_eq_true_eq] at h
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hzU, hzW⟩
  have a1 := hull_le_of_corners (fun u hu => le_hiL (dotQ n) U u hu) z hzU
  have a2 := hull_ge_of_corners (fun u hu => loL_le (dotQ n) W u hu) z hzW
  have : ((hiL (dotQ n) U : ℚ) : ℝ) < loL (dotQ n) W := by exact_mod_cast h
  linarith

theorem touchN_sound {n : Q3} {U W : List Q3} (h : touchN n U W = true) :
    IsExtreme ℝ (hullL U) (hullL U ∩ hullL W) ∧ IsExtreme ℝ (hullL W) (hullL U ∩ hullL W) := by
  simp only [touchN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hsame⟩, heq⟩ := h
  have hU : ∀ u ∈ U, dotQ n u ≤ hiL (dotQ n) U := fun u hu => le_hiL (dotQ n) U u hu
  have hW : ∀ u ∈ W, hiL (dotQ n) U ≤ dotQ n u := fun u hu => heq ▸ loL_le (dotQ n) W u hu
  have e1 := hull_inter_level_le hU
  have e2 := hull_inter_level_ge hW
  have e3 : hullL (atLevel n (hiL (dotQ n) U) U) = hullL (atLevel n (hiL (dotQ n) U) W) := by
    rw [hullL, hullL, cornerSet_eq_of_sameMembers hsame]
  have i1 : hullL U ∩ hullL W = hullL U ∩ {z | lin n z = ((hiL (dotQ n) U : ℚ) : ℝ)} := by
    apply Subset.antisymm
    · rintro z ⟨hzU, hzW⟩
      exact ⟨hzU, le_antisymm (hull_le_of_corners hU z hzU) (hull_ge_of_corners hW z hzW)⟩
    · intro z hz
      refine ⟨hz.1, ?_⟩
      rw [e1, e3, ← e2] at hz
      exact hz.1
  have i2 : hullL U ∩ hullL W = hullL W ∩ {z | lin n z = ((hiL (dotQ n) U : ℚ) : ℝ)} := by
    rw [i1, e1, e2, e3]
  refine ⟨?_, ?_⟩
  · rw [i1]; exact isExtreme_level_le (hull_le_of_corners hU)
  · rw [i2]; exact isExtreme_level_ge (hull_ge_of_corners hW)

/-- **the contact test is sound**: the two hulls meet in a set that is an extreme subset of each -/
theorem touchAny_sound {ns : List Q3} {U W : List Q3} (h : touchAny ns U W = true) :
    IsExtreme ℝ (hullL U) (hullL U ∩ hullL W) ∧ IsExtreme ℝ (hullL W) (hullL U ∩ hullL W) := by
  simp only [touchAny, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨n, _, h⟩ := h
  rcases h with ((h | h) | h) | h
  · rw [strictN_sound h]; exact ⟨isExtreme_empty _, isExtreme_empty _⟩
  · rw [inter_comm, strictN_sound h]; exact ⟨isExtreme_empty _, isExtreme_empty _⟩
  · exact touchN_sound h
  · have := touchN_sound h
    rw [inter_comm]
    exact ⟨this.2, this.1⟩

end TetrapakFive
