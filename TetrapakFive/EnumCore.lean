module

public import TetrapakFive.Complexes

@[expose] public section

/-!
# The cells of the tetrapak tiling and the check of one build order (for `Enum.lean`)

The tetrapak tiling: the cell `baseCell` (the tetrapak) and every cell obtained from a cell by reflecting one corner
in the plane of the other three (`nbrs`: the four cells across the four faces). `seqs n` lists the sets of `n` cells
built from `baseCell` by adding, one at a time, a cell across a face of a cell already present (the facet-connected
sets of `n` cells containing `baseCell`, each in every order of building).

`decideH S h`: the check of one build order `S` against a hint `h`, either two corners whose midpoint lies strictly
outside every cell (`not_convex`: the union is not convex) or a named solid and a rational motion carrying its cells
onto the cells of `S` (`matched`); `decideH_sound`. `allOK` checks a list of build orders against a list of hints;
`allOK_split` lets the check run in blocks.

Not here: that the tetrapaks of a convex face-to-face complex are, after an isometry, cells of this tiling joined
through faces and containing the base cell (the paper's argument: a tetrapak glued to another across a whole face is
the cell of the tiling across that face).
-/

namespace TetrapakFive

open Set

/-- the reflection of `v` in the plane through `a, b, d` -/
def reflQ (v a b d : Q3) : Q3 :=
  let n := crossQ (b - a) (d - a)
  v - ((2 * dotQ n (v - a)) / dotQ n n) • n

/-- the four cells across the faces of the cell `c` -/
def nbrs (c : List Q3) : List (List Q3) :=
  (List.range 4).map fun k => match c.eraseIdx k with
    | [a, b, d] => [a, b, d, reflQ (c.getD k 0) a b d]
    | _ => []

/-- the same cell (the same corners) -/
def sameCell (c d : List Q3) : Bool := c.all (· ∈ d) && d.all (· ∈ c)

def memC (d : List Q3) (S : List (List Q3)) : Bool := S.any (sameCell d)

/-- the base cell: the tetrapak -/
def baseCell : List Q3 := [![0, 0, 0], ![0, 0, 2], ![1, -1, 1], ![1, 1, 1]]

/-- add a cell across a face of a cell present, not yet present -/
def grow (S : List (List Q3)) : List (List (List Q3)) :=
  S.flatMap fun c => ((nbrs c).filter fun d => !memC d S).map fun d => S ++ [d]

/-- **the facet-connected sets of `n` cells containing the base cell**, in every order of building -/
def seqs : ℕ → List (List (List Q3))
  | 0 => []
  | 1 => [[baseCell]]
  | n + 2 => (seqs (n + 1)).flatMap grow

/-- the union of the cells -/
def unionS (S : List (List Q3)) : Set Space := {z | ∃ c ∈ S, z ∈ hullL c}

/-! ## Not convex -/

/-- `p` lies strictly beyond the plane of one face of the cell `c` (all corners of `c` on the other side) -/
def outsideQ (p : Q3) (c : List Q3) : Bool :=
  (List.range 4).any fun k => match c.eraseIdx k with
    | [a, b, d] =>
      let n := crossQ (b - a) (d - a)
      let s := dotQ n (c.getD k 0 - a)
      c.all (fun v => decide (0 ≤ s * dotQ n (v - a))) && decide (s * dotQ n (p - a) < 0)
    | _ => false

theorem outside_sound {p : Q3} {c : List Q3} (h : outsideQ p c = true) : toSp p ∉ hullL c := by
  simp only [outsideQ, List.any_eq_true] at h
  obtain ⟨k, -, hk⟩ := h
  split at hk
  · rename_i a b d _
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hall, hp⟩ := hk
    set n := crossQ (b - a) (d - a)
    set s := dotQ n (c.getD k 0 - a)
    intro hz
    have hsub : hullL c ⊆ {z | (s : ℝ) * (dotQ n a : ℝ) ≤ (s : ℝ) * lin n z} := by
      apply convexHull_min
      · rintro _ ⟨v, hv, rfl⟩
        have := hall v hv
        have e : dotQ n (v - a) = dotQ n v - dotQ n a := by simp only [dotQ, Pi.sub_apply]; ring
        rw [e] at this
        simp only [mem_ofPred_eq, lin_toSp]
        have : (s : ℝ) * ((dotQ n v : ℝ) - dotQ n a) ≥ 0 := by exact_mod_cast this
        nlinarith
      · intro x hx y hy α β hα hβ hαβ
        simp only [mem_ofPred_eq] at hx hy ⊢
        have e : lin n (α • x + β • y) = α * lin n x + β * lin n y := by
          simp only [lin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left hx hα
        have := mul_le_mul_of_nonneg_left hy hβ
        have h1 : (s : ℝ) * dotQ n a = α * (s * dotQ n a) + β * (s * dotQ n a) := by
          rw [← add_mul, hαβ, one_mul]
        nlinarith
    have hzz := hsub hz
    simp only [mem_ofPred_eq, lin_toSp] at hzz
    have e : dotQ n (p - a) = dotQ n p - dotQ n a := by simp only [dotQ, Pi.sub_apply]; ring
    rw [e] at hp
    have : (s : ℝ) * ((dotQ n p : ℝ) - dotQ n a) < 0 := by exact_mod_cast hp
    nlinarith
  · exact absurd hk (by simp)

/-- the corners of the cells -/
def cornersS (S : List (List Q3)) : List Q3 := S.flatten

/-- a midpoint of two corners outside every cell -/
def witnessOK (S : List (List Q3)) : Bool :=
  (cornersS S).any fun u => (cornersS S).any fun w => S.all (outsideQ ((1 / 2 : ℚ) • (u + w)))

theorem corner_mem {S : List (List Q3)} {u : Q3} (hu : u ∈ cornersS S) : toSp u ∈ unionS S := by
  obtain ⟨c, hc, huc⟩ := List.mem_flatten.mp hu
  exact ⟨c, hc, subset_convexHull ℝ _ ⟨u, huc, rfl⟩⟩

theorem not_convex {S : List (List Q3)} (h : witnessOK S = true) : ¬ Convex ℝ (unionS S) := by
  simp only [witnessOK, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨u, hu, w, hw, hall⟩ := h
  intro hc
  have hm := hc (corner_mem hu) (corner_mem hw) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : toSp ((1 / 2 : ℚ) • (u + w)) = (1 / 2 : ℝ) • toSp u + (1 / 2 : ℝ) • toSp w := by
    ext i; simp only [toSp_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    push_cast; ring
  rw [← e] at hm
  obtain ⟨c, hcS, hzc⟩ := hm
  exact outside_sound (hall c hcS) hzc

/-! ## An image of a named solid -/

/-- the cells of `P`, moved by `M`, are the cells of `S` -/
def movedOK (M : Mot) (P S : List (List Q3)) : Bool :=
  P.all (fun c => memC (c.map M.apQ) S) && S.all (fun d => memC d (P.map fun c => c.map M.apQ))

theorem hullL_eq_of_same {c d : List Q3} (h : sameCell c d = true) : hullL c = hullL d := by
  simp only [sameCell, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have : cornerSet c = cornerSet d := by
    ext z; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, h.1 v hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, h.2 v hv, rfl⟩
  simp only [hullL, this]

theorem matched {M : Mot} (ho : M.ortho = true) {P S : List (List Q3)} (hm : movedOK M P S = true) :
    unionS S = M.mo ho '' unionS P := by
  simp only [movedOK, Bool.and_eq_true, List.all_eq_true, memC, List.any_eq_true] at hm
  obtain ⟨h1, h2⟩ := hm
  ext z; constructor
  · rintro ⟨d, hd, hz⟩
    obtain ⟨_, hc', hs⟩ := h2 d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [hullL_eq_of_same hs, ← Mot.mo_hullL M ho c] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    exact ⟨y, ⟨c, hc, hy⟩, hyz⟩
  · rintro ⟨y, ⟨c, hc, hy⟩, rfl⟩
    obtain ⟨d, hd, hs⟩ := h1 c hc
    refine ⟨d, hd, ?_⟩
    rw [← hullL_eq_of_same hs, ← Mot.mo_hullL M ho c]
    exact ⟨y, hy, rfl⟩

/-! ## The named solids as unions of their cells -/

def named : List (List (List Q3)) :=
  [[baseCell], List.ofFn twoCells, List.ofFn threeCells, List.ofFn fourACells, List.ofFn fourBCells]

theorem unionS_ofFn {m : ℕ} (L : Fin m → List Q3) : unionS (List.ofFn L) = ⋃ i, hullL (L i) := by
  ext z; simp only [unionS, List.mem_ofFn, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨c, ⟨i, rfl⟩, hz⟩; exact ⟨i, hz⟩
  · rintro ⟨i, hz⟩; exact ⟨_, ⟨i, rfl⟩, hz⟩

theorem union_eq {m : ℕ} {X : Set Space} {C : List Q3} (hX : X = hullL C) (L : Fin m → List Q3)
    (hcov : X ⊆ ⋃ i, hullL (L i)) (hsub : ∀ i, (L i).all (inHull2 C) = true) : unionS (List.ofFn L) = X := by
  rw [unionS_ofFn]
  exact Subset.antisymm (iUnion_subset fun i => hX ▸ hullL_sub_of_inHull2 (hsub i)) hcov

theorem named_union : ∀ P ∈ named, unionS P ∈ ({tetrapak, two, three, fourA, fourB} : Set (Set Space)) := by
  intro P hP
  simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · left
    have h : baseCell = pieceL 0 := by decide +kernel
    rw [tetrapak_eq_hullL, ← h]
    ext z; simp [unionS]
  · right; left; exact union_eq two_eq_hullL twoCells two_cover (by decide +kernel)
  · right; right; left; exact union_eq three_eq_hullL threeCells three_cover (by decide +kernel)
  · right; right; right; left; exact union_eq fourA_eq_hullL fourACells fourA_cover (by decide +kernel)
  · right; right; right; right; exact union_eq fourB_eq_hullL fourBCells fourB_cover (by decide +kernel)

/-! ## Hints and the check of one build order -/

/-- a hint for one build order: two corners whose midpoint lies outside every cell, or the index of a named solid
and a motion carrying its cells onto the cells of the build order -/
inductive Hint
  | wit (u w : Q3)
  | mat (k : ℕ) (M : Mot)

/-- the check of one build order with its hint -/
def decideH (S : List (List Q3)) : Hint → Bool
  | .wit u w => (cornersS S).contains u && (cornersS S).contains w && S.all (outsideQ ((1 / 2 : ℚ) • (u + w)))
  | .mat k M => decide (k < named.length) && M.ortho && movedOK M (named.getD k []) S

/-- the conclusion for one build order -/
def Settled (S : List (List Q3)) : Prop :=
  ¬ Convex ℝ (unionS S) ∨
    ∃ X ∈ ({tetrapak, two, three, fourA, fourB} : Set (Set Space)), ∃ g : Space ≃ᵃⁱ[ℝ] Space, unionS S = g '' X

theorem decideH_sound {S : List (List Q3)} {h : Hint} (hd : decideH S h = true) : Settled S := by
  cases h with
  | wit u w =>
    left
    simp only [decideH, Bool.and_eq_true, List.contains_iff_mem] at hd
    obtain ⟨⟨hu, hw⟩, hall⟩ := hd
    apply not_convex
    simp only [witnessOK, List.any_eq_true]
    exact ⟨u, hu, w, hw, hall⟩
  | mat k M =>
    right
    simp only [decideH, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hk, ho⟩, hm⟩ := hd
    have hP : named.getD k [] ∈ named := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    exact ⟨_, named_union _ hP, M.mo ho, matched ho hm⟩

/-- the build orders `L` checked one by one against the hints `H` -/
def allOK : List (List (List Q3)) → List Hint → Bool
  | [], [] => true
  | S :: L, h :: H => decideH S h && allOK L H
  | _, _ => false

theorem allOK_sound : ∀ {L : List (List (List Q3))} {H : List Hint}, allOK L H = true → ∀ S ∈ L, Settled S
  | [], _, _, S, hS => absurd hS (List.not_mem_nil)
  | _ :: _, [], h, _, _ => by simp [allOK] at h
  | S' :: L, h :: H, hok, S, hS => by
    simp only [allOK, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hS with rfl | hS
    · exact decideH_sound hok.1
    · exact allOK_sound hok.2 S hS

theorem allOK_append : ∀ {L₁ L₂ : List (List (List Q3))} {H₁ H₂ : List Hint}, allOK L₁ H₁ = true →
    allOK L₂ H₂ = true → allOK (L₁ ++ L₂) (H₁ ++ H₂) = true
  | [], L₂, [], H₂, _, h₂ => by simpa using h₂
  | [], _, _ :: _, _, h₁, _ => by simp [allOK] at h₁
  | _ :: _, _, [], _, h₁, _ => by simp [allOK] at h₁
  | S :: L₁, L₂, h :: H₁, H₂, h₁, h₂ => by
    simp only [allOK, Bool.and_eq_true] at h₁
    simp only [List.cons_append, allOK, Bool.and_eq_true]
    exact ⟨h₁.1, allOK_append h₁.2 h₂⟩

theorem allOK_split (k : ℕ) {L : List (List (List Q3))} {H : List Hint} (h₁ : allOK (L.take k) (H.take k) = true)
    (h₂ : allOK (L.drop k) (H.drop k) = true) : allOK L H = true := by
  rw [← List.take_append_drop k L, ← List.take_append_drop k H]
  exact allOK_append h₁ h₂

end TetrapakFive
