module

public import TetrapakFive.Rigid

@[expose] public section

/-!
# Neighbours in a face-to-face tiling

* `exists_neighbour`: a point of a tile that is a limit of points outside it lies in another tile.
* `extreme_centroid`: an extreme subset that contains the centroid of three points of the set contains the three.
* `corner_extreme`, `extremePoints_five_image`: the extreme points of a copy of the solid are the images of the
  seven corners.
* `corner_of_neighbour`: a corner of a tile that lies in a second tile is a corner of the second tile.
* `tiles_ne`: two different tiles of a tiling are different sets.
* `inT`, `outT`, `clashOK`: Boolean tests on rational points; `clash_sound`: two copies with a clash certificate
  do not meet in a common face.
-/

namespace TetrapakFive

open Set Filter Topology

section general

variable {ι : Type} {g : ι → Space ≃ᵃⁱ[ℝ] Space} {P : Set Space}

theorem tile_closed (hT : IsTiling P g) (j : ι) : IsClosed (g j '' P) :=
  (hT.1.1.image (g j).continuous).isClosed

/-- a point in the closure of the complement of the tile `i` lies in another tile -/
theorem exists_neighbour (hT : IsTiling P g) (i : ι) {x : Space} (hx : x ∈ closure (g i '' P)ᶜ) :
    ∃ j, j ≠ i ∧ x ∈ g j '' P := by
  have hfin := hT.2.2.2.2 (Metric.ball x 1) Metric.isBounded_ball
  have hU : IsClosed (⋃ j ∈ {j | (g j '' P ∩ Metric.ball x 1).Nonempty} \ {i}, g j '' P) :=
    (hfin.subset diff_subset).isClosed_biUnion fun j _ => tile_closed hT j
  have hsub : Metric.ball x 1 ∩ (g i '' P)ᶜ ⊆ ⋃ j ∈ {j | (g j '' P ∩ Metric.ball x 1).Nonempty} \ {i}, g j '' P := by
    rintro y ⟨hyB, hyA⟩
    have hy : y ∈ ⋃ j, g j '' P := by rw [hT.2.2.1]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    refine mem_iUnion₂.mpr ⟨j, ⟨⟨y, hj, hyB⟩, ?_⟩, hj⟩
    intro hji
    rw [mem_singleton_iff] at hji
    subst hji
    exact hyA hj
  have hx' : x ∈ closure (Metric.ball x 1 ∩ (g i '' P)ᶜ) :=
    Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hx⟩
  obtain ⟨j, hjJ, hj⟩ := mem_iUnion₂.mp (closure_minimal hsub hU hx')
  exact ⟨j, fun h => hjJ.2 (mem_singleton_iff.mpr h), hj⟩

/-- two different tiles of a tiling are different sets -/
theorem tiles_ne (hT : IsTiling P g) {i j : ι} (hij : i ≠ j) : g i '' P ≠ g j '' P := by
  intro h
  have hd : Disjoint (interior (g i '' P)) (interior (g j '' P)) := hT.2.2.2.1 hij
  rw [h, disjoint_self] at hd
  have hne : (interior (g j '' P)).Nonempty := by
    have := (g j).toHomeomorph.image_interior P
    have h2 : (g j) '' interior P = interior (g j '' P) := this
    rw [← h2]
    exact hT.1.2.2.image _
  rw [hd] at hne
  exact not_nonempty_empty hne

end general

theorem symm_image_image (h : Space ≃ᵃⁱ[ℝ] Space) (X : Set Space) : h.symm '' (h '' X) = X := by
  rw [image_image]; simp

/-- extreme subsets pulled back along an isometry -/
theorem extreme_pull (h : Space ≃ᵃⁱ[ℝ] Space) {X Y : Set Space} (hE : IsExtreme ℝ (h '' X) (h '' X ∩ h '' Y)) :
    IsExtreme ℝ X (X ∩ Y) := by
  have := isExtreme_image hE h.symm
  rwa [← image_inter h.injective, symm_image_image, symm_image_image] at this

theorem extreme_centroid_one {A F : Set Space} (hA : Convex ℝ A) (h : IsExtreme ℝ A F) {p q r : Space} (hp : p ∈ A)
    (hq : q ∈ A) (hr : r ∈ A) (hc : (1 / 3 : ℝ) • p + (1 / 3 : ℝ) • q + (1 / 3 : ℝ) • r ∈ F) : p ∈ F := by
  have hm : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • r ∈ A := hA hq hr (by norm_num) (by norm_num) (by norm_num)
  refine h.left_mem_of_mem_openSegment hp hm hc ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [smul_add, smul_smul, smul_smul, ← add_assoc]
  norm_num

/-- an extreme subset containing the centroid of three points of the set contains the three points -/
theorem extreme_centroid {A F : Set Space} (hA : Convex ℝ A) (h : IsExtreme ℝ A F) {p q r : Space} (hp : p ∈ A)
    (hq : q ∈ A) (hr : r ∈ A) (hc : (1 / 3 : ℝ) • p + (1 / 3 : ℝ) • q + (1 / 3 : ℝ) • r ∈ F) :
    p ∈ F ∧ q ∈ F ∧ r ∈ F := by
  refine ⟨extreme_centroid_one hA h hp hq hr hc, extreme_centroid_one hA h hq hp hr ?_,
    extreme_centroid_one hA h hr hp hq ?_⟩
  · rwa [add_comm ((1 / 3 : ℝ) • q) ((1 / 3 : ℝ) • p)]
  · rwa [add_comm ((1 / 3 : ℝ) • r) ((1 / 3 : ℝ) • p), add_assoc, add_comm ((1 / 3 : ℝ) • r), ← add_assoc]

/-- a corner of one set that lies in a second set, where the two meet in a common face, is a corner of the
second -/
theorem corner_of_neighbour {A B : Set Space} (hAB : IsExtreme ℝ A (A ∩ B)) (hBA : IsExtreme ℝ B (B ∩ A))
    {y : Space} (hyA : y ∈ A.extremePoints ℝ) (hy : y ∈ A ∩ B) : y ∈ B.extremePoints ℝ := by
  have h1 : y ∈ (A ∩ B).extremePoints ℝ := by rw [hAB.extremePoints_eq]; exact ⟨hy, hyA⟩
  rw [inter_comm] at h1
  exact hBA.extremePoints_subset_extremePoints h1

theorem extreme_image_point (e : Space ≃ᵃⁱ[ℝ] Space) {A : Set Space} {x : Space} (hx : x ∈ A.extremePoints ℝ) :
    e x ∈ (e '' A).extremePoints ℝ := by
  have := isExtreme_image (isExtreme_singleton.mpr hx) e
  rw [image_singleton] at this
  exact isExtreme_singleton.mp this

/-! ## The corners of the solid -/

/-- for each corner a functional with its only maximum there -/
def cornerNormals : List Q3 :=
  [![-2, 0, -1], ![-1, 0, 1], ![0, -1, -1], ![1, -2, 1], ![0, 1, -1], ![1, 2, 1], ![1, 0, 0]]

theorem cornerNormals_ok : ∀ p ∈ cornersP, ∃ n ∈ cornerNormals,
    atLevel n (hiL (dotQ n) cornersP) cornersP = [p] := by decide +kernel

theorem corner_extreme {p : Q3} (hp : p ∈ cornersP) : toSp p ∈ five.extremePoints ℝ := by
  obtain ⟨n, _, hlev⟩ := cornerNormals_ok p hp
  have hU : ∀ u ∈ cornersP, dotQ n u ≤ hiL (dotQ n) cornersP := fun u hu => le_hiL (dotQ n) cornersP u hu
  have e := hull_inter_level_le hU
  have ex := isExtreme_level_le (A := hullL cornersP) (hull_le_of_corners hU)
  have e1 : hullL [p] = {toSp p} := by
    rw [hullL, cornerSet_cons, cornerSet_nil, insert_empty_eq, convexHull_singleton]
  rw [e, hlev, e1] at ex
  rw [five_eq_hullL]
  exact isExtreme_singleton.mp ex

theorem extremePoints_five_image (e : Space ≃ᵃⁱ[ℝ] Space) {y : Space} (hy : y ∈ (e '' five).extremePoints ℝ) :
    ∃ p ∈ cornersP, y = e (toSp p) := by
  rw [five_eq_hullL, hullL, image_hull] at hy
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := extremePoints_convexHull_subset hy
  exact ⟨p, hp, rfl⟩

theorem convex_five : Convex ℝ five := convex_convexHull ℝ _

/-- the `i`-th corner -/
def cP (i : ℕ) : Q3 := cornersP.getD i 0

theorem cP_mem {i : ℕ} (h : i < 7) : cP i ∈ cornersP := by
  interval_cases i <;> decide +kernel

theorem mem_cP {p : Q3} (hp : p ∈ cornersP) : ∃ i, i < 7 ∧ cP i = p := by
  simp only [cornersP, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩, ⟨3, by norm_num, rfl⟩,
    ⟨4, by norm_num, rfl⟩, ⟨5, by norm_num, rfl⟩, ⟨6, by norm_num, rfl⟩]

/-- the rational squared distance -/
def sqdQ (u v : Q3) : ℚ := dotQ (u - v) (u - v)

theorem sqd_toSp (u v : Q3) : sqd (toSp u) (toSp v) = (sqdQ u v : ℝ) := by
  simp only [sqd, sqdQ, dotQ, toSp_apply, Pi.sub_apply]
  push_cast; ring

/-- two isometries with the same values at two pairs of rational points: the pairs are at the same distance -/
theorem dist_match (e e' : Space ≃ᵃⁱ[ℝ] Space) {u v u' v' : Q3} (h1 : e (toSp u) = e' (toSp u'))
    (h2 : e (toSp v) = e' (toSp v')) : sqdQ u' v' = sqdQ u v := by
  have := sqd_map e (toSp u) (toSp v)
  rw [h1, h2, sqd_map, sqd_toSp, sqd_toSp] at this
  exact_mod_cast this

/-! ## Rational membership tests -/

/-- the inverse motion on rational vectors (for an orthogonal `A`) -/
def pre (N : Mot) (v : Q3) : Q3 :=
  fun i => N.A 0 i * (v 0 - N.t 0) + N.A 1 i * (v 1 - N.t 1) + N.A 2 i * (v 2 - N.t 2)

/-- the rational point `v` lies in the copy `N` of the solid -/
def inT (N : Mot) (v : Q3) : Bool := decide (N.apQ (pre N v) = v) && inQ (pre N v)

/-- the rational point `v` does not lie in the copy `N` of the solid -/
def outT (N : Mot) (v : Q3) : Bool := decide (N.apQ (pre N v) = v) && decide (inQ (pre N v) = false)

theorem inT_sound {N : Mot} (ho : N.ortho = true) {v : Q3} (h : inT N v = true) : toSp v ∈ N.mo ho '' five := by
  simp only [inT, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨toSp (pre N v), (toSp_mem_five _).mpr h.2, by rw [N.mo_toSp, h.1]⟩

theorem outT_sound {N : Mot} (ho : N.ortho = true) {v : Q3} (h : outT N v = true) : toSp v ∉ N.mo ho '' five := by
  simp only [outT, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨z, hz, hzv⟩
  have hzz : z = toSp (pre N v) := (N.mo ho).injective (by rw [hzv, N.mo_toSp, h.1])
  rw [hzz, toSp_mem_five, h.2] at hz
  exact Bool.false_ne_true hz

/-- the point of the segment `p q` at the parameter `t` -/
def segPt (p q : Q3) (t : ℚ) : Q3 := fun i => p i + t * (q i - p i)

theorem segPt_mem (p q : Q3) {t : ℚ} (h0 : 0 < t) (h1 : t < 1) :
    toSp (segPt p q t) ∈ openSegment ℝ (toSp p) (toSp q) := by
  have h0' : (0 : ℝ) < t := by exact_mod_cast h0
  have h1' : (t : ℝ) < 1 := by exact_mod_cast h1
  refine ⟨1 - t, t, by linarith, h0', by ring, ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, toSp_apply, smul_eq_mul, segPt]
  push_cast; ring

/-- **the clash test**: a point of the open segment `p q` lies in both copies; `p` and `q` lie in one copy (`M`
if `side`, else `N`) and `p` does not lie in the other -/
def clashOK (M N : Mot) (side : Bool) (p q : Q3) (t : ℚ) : Bool :=
  decide (0 < t) && decide (t < 1) && inT M (segPt p q t) && inT N (segPt p q t) &&
    (if side then inT M p && inT M q && outT N p else inT N p && inT N q && outT M p)

/-- two copies with a clash certificate do not meet in a common face of both -/
theorem clash_sound {M N : Mot} (hM : M.ortho = true) (hN : N.ortho = true) {side : Bool} {p q : Q3} {t : ℚ}
    (h : clashOK M N side p q t = true) :
    ¬ (IsExtreme ℝ (M.mo hM '' five) (M.mo hM '' five ∩ N.mo hN '' five) ∧
      IsExtreme ℝ (N.mo hN '' five) (N.mo hN '' five ∩ M.mo hM '' five)) := by
  simp only [clashOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, mM⟩, mN⟩, hs⟩ := h
  rintro ⟨e1, e2⟩
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hs
    obtain ⟨⟨pN, qN⟩, pM⟩ := hs
    exact outT_sound hM pM (e2.left_mem_of_mem_openSegment (inT_sound hN pN) (inT_sound hN qN)
      ⟨inT_sound hN mN, inT_sound hM mM⟩ (segPt_mem p q h0 h1)).2
  · simp only [↓reduceIte, Bool.and_eq_true] at hs
    obtain ⟨⟨pM, qM⟩, pN⟩ := hs
    exact outT_sound hN pN (e1.left_mem_of_mem_openSegment (inT_sound hM pM) (inT_sound hM qM)
      ⟨inT_sound hM mM, inT_sound hN mN⟩ (segPt_mem p q h0 h1)).2

end TetrapakFive
