module

public import TetrapakFive.Neighbour

@[expose] public section

/-!
# The case tree and its soundness

A state is a list of placed copies of the solid, as rational motions (`S 0, …, S (len - 1)`). A `Tree` refutes
the placing of one more copy `N`:

* `twin l`: `N` is the same set as the placed copy `l`, by another motion (or `l` is the copy whose neighbour is
  looked for);
* `clash l side p q t`: `N` and the placed copy `l` do not meet in a common face (`clashOK`);
* `grow k i1 i2 i3 n kids`: `N` is placed; the corners `i1 i2 i3` of the solid lie on its facet with the outer
  normal `n`, and the copy across that facet of the copy `k` is looked for. Its motion sends three corners
  `a b c`, at the same distances, to the images of `i1 i2 i3`; for every such `a b c` the list `kids` has an entry
  `cons a b c N1 N2 T1 T2`: the two motions with those values (mirror images of each other) and the trees
  refuting them.

`chk` checks a tree (a Boolean function for the kernel); `chk_sound`: with a checked tree, no face-to-face tiling
contains the state.
-/

namespace TetrapakFive

open Set Filter Topology

/-- the case tree (`nil`, `cons` form the list of entries of a `grow` node) -/
inductive Tree where
  | twin (l : ℕ)
  | clash (l : ℕ) (side : Bool) (p q : Q3) (t : ℚ)
  | grow (k i1 i2 i3 : ℕ) (n : Q3) (kids : Tree)
  | nil
  | cons (a b c : ℕ) (N1 N2 : Mot) (T1 T2 rest : Tree)

/-- the list of entries has an entry for the corners `a b c` -/
def kidsHave : Tree → ℕ → ℕ → ℕ → Bool
  | .cons a b c _ _ _ _ rest, a', b', c' => (decide (a = a') && decide (b = b') && decide (c = c')) || kidsHave rest a' b' c'
  | _, _, _, _ => false

/-- the state with one more copy -/
def ext (S : ℕ → Mot) (len : ℕ) (N : Mot) : ℕ → Mot := fun r => if r = len then N else S r

/-- the two copies are the same set -/
def sameSet (M N : Mot) : Bool := sameMembers (cornersP.map N.apQ) (cornersP.map M.apQ)

/-- the two motions differ at one of four points -/
def differ (M N : Mot) : Bool :=
  ([![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : List Q3).any fun v => decide (N.apQ v ≠ M.apQ v)

/-- the corners `i1 i2 i3` lie on the facet with the outer normal `n` -/
def growOK (k i1 i2 i3 : ℕ) (n : Q3) (len : ℕ) : Bool :=
  decide (k < len) && decide (i1 < 7) && decide (i2 < 7) && decide (i3 < 7) && decide (0 < dotQ n n) &&
    decide (dotQ n (cP i1) = hiL (dotQ n) cornersP) && decide (dotQ n (cP i2) = hiL (dotQ n) cornersP) &&
    decide (dotQ n (cP i3) = hiL (dotQ n) cornersP)

/-- the corners `a b c` are at the same distances as `i1 i2 i3` -/
def matchD (i1 i2 i3 a b c : ℕ) : Bool :=
  decide (sqdQ (cP a) (cP b) = sqdQ (cP i1) (cP i2)) && decide (sqdQ (cP a) (cP c) = sqdQ (cP i1) (cP i3)) &&
    decide (sqdQ (cP b) (cP c) = sqdQ (cP i2) (cP i3))

/-- every triple of corners at the right distances has an entry -/
def coverOK (kids : Tree) (i1 i2 i3 : ℕ) : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun c =>
    !matchD i1 i2 i3 a b c || kidsHave kids a b c

/-- the entry `a b c N1 N2`: both motions are orthogonal, send `a b c` to the images of `i1 i2 i3` under `M`, and
differ at a point off the plane -/
def kidOK (M : Mot) (i1 i2 i3 a b c : ℕ) (N1 N2 : Mot) : Bool :=
  N1.ortho && N2.ortho &&
    decide (dotQ (crossQ (cP b - cP a) (cP c - cP a)) (crossQ (cP b - cP a) (cP c - cP a)) ≠ 0) &&
    decide (N1.apQ (cP a) = M.apQ (cP i1)) && decide (N1.apQ (cP b) = M.apQ (cP i2)) &&
    decide (N1.apQ (cP c) = M.apQ (cP i3)) && decide (N2.apQ (cP a) = N1.apQ (cP a)) &&
    decide (N2.apQ (cP b) = N1.apQ (cP b)) && decide (N2.apQ (cP c) = N1.apQ (cP c)) &&
    decide (N1.apQ (cP a + crossQ (cP b - cP a) (cP c - cP a)) ≠ N2.apQ (cP a + crossQ (cP b - cP a) (cP c - cP a)))

/-- **the check of a case tree**. With `true`: the tree refutes the new copy `N` (the neighbour of the copy `kp`)
in the state `S`, `len`. With `false`: the tree is a list of entries for the facet `i1 i2 i3` of the copy `kp` -/
def chk : Tree → Bool → (ℕ → Mot) → ℕ → Mot → ℕ → ℕ → ℕ → ℕ → Bool
  | .twin l, true, S, len, N, kp, _, _, _ =>
      decide (l < len) && sameSet (S l) N && (decide (l = kp) || differ (S l) N)
  | .clash l side p q t, true, S, len, N, _, _, _, _ => decide (l < len) && clashOK (S l) N side p q t
  | .grow k i1 i2 i3 n kids, true, S, len, N, _, _, _, _ =>
      growOK k i1 i2 i3 n (len + 1) && coverOK kids i1 i2 i3 && chk kids false (ext S len N) (len + 1) N k i1 i2 i3
  | .nil, false, _, _, _, _, _, _, _ => true
  | .cons a b c N1 N2 T1 T2 rest, false, S, len, N, kp, i1, i2, i3 =>
      kidOK (S kp) i1 i2 i3 a b c N1 N2 && chk T1 true S len N1 kp 0 0 0 && chk T2 true S len N2 kp 0 0 0 &&
        chk rest false S len N kp i1 i2 i3
  | _, _, _, _, _, _, _, _, _ => false

/-! ## Soundness -/

section sound

variable {ι : Type} (g : ι → Space ≃ᵃⁱ[ℝ] Space) (h : Space ≃ᵃⁱ[ℝ] Space)

/-- the state is part of the tiling `g` (moved by `h`): the copy `r` is the tile `idx r` -/
def Real (S : ℕ → Mot) (len : ℕ) (idx : ℕ → ι) : Prop :=
  ∀ r, r < len → ∃ ho : (S r).ortho = true, ∀ x, g (idx r) x = h ((S r).mo ho x)

/-- no tile of a tiling containing the state is the copy `N`, as a tile other than the copy `kp` -/
def Dead (S : ℕ → Mot) (len : ℕ) (N : Mot) (kp : ℕ) : Prop :=
  ∀ idx, Real g h S len idx → ∀ (j : ι) (ho : N.ortho = true), (∀ x, g j x = h (N.mo ho x)) →
    (kp < len → j ≠ idx kp) → False

variable {g h}

theorem image_rep {e : Space ≃ᵃⁱ[ℝ] Space} {N : Mot} {ho : N.ortho = true} (hrep : ∀ x, e x = h (N.mo ho x)) :
    e '' five = h '' (N.mo ho '' five) := by
  rw [image_image]; exact image_congr fun x _ => hrep x

theorem lin_smul (n : Q3) (a : ℝ) (x : Space) : lin n (a • x) = a * lin n x := (lin_isLinear n).map_smul a x

theorem twin_dead (hF : IsFaceToFace five g) {S : ℕ → Mot} {len : ℕ} {N : Mot} {kp l : ℕ} (hl : l < len)
    (hs : sameSet (S l) N = true) (hd : l = kp ∨ differ (S l) N = true) : Dead g h S len N kp := by
  intro idx hR j ho hrep hkp
  obtain ⟨hoM, hrepM⟩ := hR l hl
  have hset : N.mo ho '' five = (S l).mo hoM '' five := by
    rw [five_eq_hullL, Mot.mo_hullL, Mot.mo_hullL, hullL, hullL, cornerSet_eq_of_sameMembers hs]
  by_cases hj : j = idx l
  · rcases hd with hd | hd
    · subst hd; exact hkp hl hj
    · simp only [differ, List.any_eq_true, decide_eq_true_eq] at hd
      obtain ⟨v, _, hv⟩ := hd
      apply hv
      have e1 := hrep (toSp v)
      rw [hj, hrepM (toSp v)] at e1
      have e2 := h.injective e1
      rw [Mot.mo_toSp, Mot.mo_toSp] at e2
      exact (toSp_inj e2).symm
  · apply tiles_ne hF.1 hj
    rw [image_rep hrep, image_rep hrepM, hset]

theorem clash_dead (hF : IsFaceToFace five g) {S : ℕ → Mot} {len : ℕ} {N : Mot} {kp l : ℕ} (hl : l < len)
    {side : Bool} {p q : Q3} {t : ℚ} (hc : clashOK (S l) N side p q t = true) : Dead g h S len N kp := by
  intro idx hR j ho hrep _
  obtain ⟨hoM, hrepM⟩ := hR l hl
  apply clash_sound hoM ho hc
  by_cases hj : j = idx l
  · have hset : N.mo ho '' five = (S l).mo hoM '' five := by
      apply image_congr
      intro x _
      have e1 := hrep x
      rw [hj, hrepM x] at e1
      exact (h.injective e1).symm
    rw [hset, inter_self]
    exact ⟨IsExtreme.rfl, IsExtreme.rfl⟩
  · have E1 := hF.2 (idx l) j (Ne.symm hj)
    have E2 := hF.2 j (idx l) hj
    rw [image_rep hrep, image_rep hrepM] at E1 E2
    exact ⟨extreme_pull h E1, extreme_pull h E2⟩

theorem real_ext {S : ℕ → Mot} {len : ℕ} {idx : ℕ → ι} (hR : Real g h S len idx) {N : Mot} {j : ι}
    (ho : N.ortho = true) (hrep : ∀ x, g j x = h (N.mo ho x)) :
    Real g h (ext S len N) (len + 1) (fun r => if r = len then j else idx r) := by
  intro r hr
  by_cases hrl : r = len
  · simp only [ext, hrl, if_true]
    exact ⟨ho, hrep⟩
  · simp only [ext, hrl, if_false]
    exact hR r (by omega)

/-- the step at a `grow` node: the copy across the facet is one of the two motions of an entry -/
theorem grow_dead (hF : IsFaceToFace five g) {S : ℕ → Mot} {len : ℕ} {k i1 i2 i3 : ℕ} {n : Q3}
    (hg : growOK k i1 i2 i3 n len = true)
    (hkids : ∀ a b c, a < 7 → b < 7 → c < 7 → matchD i1 i2 i3 a b c = true →
      ∃ N1 N2, kidOK (S k) i1 i2 i3 a b c N1 N2 = true ∧ Dead g h S len N1 k ∧ Dead g h S len N2 k)
    {idx : ℕ → ι} (hR : Real g h S len idx) : False := by
  simp only [growOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, h1⟩, h2⟩, h3⟩, hn⟩, l1⟩, l2⟩, l3⟩ := hg
  obtain ⟨hoM, hrepM⟩ := hR k hk
  have c1 : toSp (cP i1) ∈ five := by rw [five_eq_hullL]; exact subset_convexHull ℝ _ ⟨_, cP_mem h1, rfl⟩
  have c2 : toSp (cP i2) ∈ five := by rw [five_eq_hullL]; exact subset_convexHull ℝ _ ⟨_, cP_mem h2, rfl⟩
  have c3 : toSp (cP i3) ∈ five := by rw [five_eq_hullL]; exact subset_convexHull ℝ _ ⟨_, cP_mem h3, rfl⟩
  set ctr : Space := (1 / 3 : ℝ) • toSp (cP i1) + (1 / 3 : ℝ) • toSp (cP i2) + (1 / 3 : ℝ) • toSp (cP i3) with hctr
  have cc : ctr ∈ five := by
    have hm : (1 / 2 : ℝ) • toSp (cP i2) + (1 / 2 : ℝ) • toSp (cP i3) ∈ five :=
      convex_five c2 c3 (by norm_num) (by norm_num) (by norm_num)
    have := convex_five c1 hm (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (0 : ℝ) ≤ 2 / 3 by norm_num) (by norm_num)
    rw [smul_add, smul_smul, smul_smul, ← add_assoc] at this
    norm_num at this
    rw [hctr]
    norm_num
    exact this
  -- the points beyond the facet are outside the solid
  have hlin : lin n ctr = (hiL (dotQ n) cornersP : ℚ) := by
    rw [hctr, lin_add, lin_add, lin_smul, lin_smul, lin_smul, lin_toSp, lin_toSp, lin_toSp, l1, l2, l3]
    ring
  have hout : ∀ m : ℕ, ctr + (1 / ((m : ℝ) + 1)) • toSp n ∉ five := by
    intro m hm
    rw [five_eq_hullL] at hm
    have hle := hull_le_of_corners (fun u hu => le_hiL (dotQ n) cornersP u hu) _ hm
    rw [lin_add, lin_smul, lin_toSp, hlin] at hle
    have hpos : (0 : ℝ) < dotQ n n := by exact_mod_cast hn
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    nlinarith
  have hcl : g (idx k) ctr ∈ closure (g (idx k) '' five)ᶜ := by
    have t1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have t2 : Tendsto (fun m : ℕ => ctr + (1 / ((m : ℝ) + 1)) • toSp n) atTop (𝓝 (ctr + (0 : ℝ) • toSp n)) :=
      tendsto_const_nhds.add (t1.smul_const _)
    rw [zero_smul, add_zero] at t2
    have t3 := ((g (idx k)).continuous.tendsto ctr).comp t2
    refine mem_closure_of_tendsto t3 (Eventually.of_forall fun m => ?_)
    rintro ⟨z, hz, hzz⟩
    have hzm : z = ctr + (1 / ((m : ℝ) + 1)) • toSp n := (g (idx k)).injective hzz
    rw [hzm] at hz
    exact hout m hz
  obtain ⟨j, hji, hmem⟩ := exists_neighbour hF.1 (idx k) hcl
  have E1 := hF.2 (idx k) j (Ne.symm hji)
  have E2 := hF.2 j (idx k) hji
  -- the three corners lie in the neighbour
  have E1' := isExtreme_image E1 (g (idx k)).symm
  rw [symm_image_image] at E1'
  have hcF : ctr ∈ (g (idx k)).symm '' (g (idx k) '' five ∩ g j '' five) :=
    ⟨g (idx k) ctr, ⟨⟨ctr, cc, rfl⟩, hmem⟩, (g (idx k)).symm_apply_apply ctr⟩
  obtain ⟨f1, f2, f3⟩ := extreme_centroid convex_five E1' c1 c2 c3 hcF
  have back : ∀ p : Q3, toSp p ∈ (g (idx k)).symm '' (g (idx k) '' five ∩ g j '' five) →
      g (idx k) (toSp p) ∈ g (idx k) '' five ∩ g j '' five := by
    rintro p ⟨y, hy, hyp⟩
    rw [← hyp, AffineIsometryEquiv.apply_symm_apply]
    exact hy
  have corner : ∀ i, i < 7 → toSp (cP i) ∈ (g (idx k)).symm '' (g (idx k) '' five ∩ g j '' five) →
      ∃ a, a < 7 ∧ g (idx k) (toSp (cP i)) = g j (toSp (cP a)) := by
    intro i hi hmemi
    have hex := corner_of_neighbour E1 E2
      (extreme_image_point (g (idx k)) (corner_extreme (cP_mem hi))) (back _ hmemi)
    obtain ⟨p, hp, hpe⟩ := extremePoints_five_image (g j) hex
    obtain ⟨a, ha, rfl⟩ := mem_cP hp
    exact ⟨a, ha, hpe⟩
  obtain ⟨a, ha, ea⟩ := corner i1 h1 f1
  obtain ⟨b, hb, eb⟩ := corner i2 h2 f2
  obtain ⟨c, hc, ec⟩ := corner i3 h3 f3
  have hmatch : matchD i1 i2 i3 a b c = true := by
    simp only [matchD, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨dist_match _ _ ea eb, dist_match _ _ ea ec⟩, dist_match _ _ eb ec⟩
  obtain ⟨N1, N2, hkid, D1, D2⟩ := hkids a b c ha hb hc hmatch
  simp only [kidOK, Bool.and_eq_true, decide_eq_true_eq] at hkid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, hw⟩, n1a⟩, n1b⟩, n1c⟩, n2a⟩, n2b⟩, n2c⟩, hdiff⟩ := hkid
  have val : ∀ (i a : ℕ), g (idx k) (toSp (cP i)) = g j (toSp (cP a)) → N1.apQ (cP a) = (S k).apQ (cP i) →
      ((g j).trans h.symm) (toSp (cP a)) = toSp (N1.apQ (cP a)) := by
    intro i a e hN
    rw [AffineIsometryEquiv.coe_trans, Function.comp_apply, ← e, hrepM, AffineIsometryEquiv.symm_apply_apply,
      Mot.mo_toSp, hN]
  rcases rigid2 ((g j).trans h.symm) N1 N2 o1 o2 (cP a) (cP b) (cP c) hw (val i1 a ea n1a) (val i2 b eb n1b)
    (val i3 c ec n1c) n2a n2b n2c hdiff with hr | hr
  · refine D1 idx hR j o1 (fun x => ?_) (fun _ => hji)
    have := hr x
    rwa [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.symm_apply_eq] at this
  · refine D2 idx hR j o2 (fun x => ?_) (fun _ => hji)
    have := hr x
    rwa [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.symm_apply_eq] at this

/-- **a checked tree refutes the new copy** -/
theorem chk_sound (hF : IsFaceToFace five g) (T : Tree) :
    (∀ S len N kp i1 i2 i3, chk T true S len N kp i1 i2 i3 = true → Dead g h S len N kp) ∧
    (∀ S len N kp i1 i2 i3, chk T false S len N kp i1 i2 i3 = true → ∀ a b c, kidsHave T a b c = true →
      ∃ N1 N2, kidOK (S kp) i1 i2 i3 a b c N1 N2 = true ∧ Dead g h S len N1 kp ∧ Dead g h S len N2 kp) := by
  induction T with
  | twin l =>
    refine ⟨fun S len N kp i1 i2 i3 hc => ?_, fun S len N kp i1 i2 i3 hc => ?_⟩
    · simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      exact twin_dead hF hc.1.1 hc.1.2 hc.2
    · simp [chk] at hc
  | clash l side p q t =>
    refine ⟨fun S len N kp i1 i2 i3 hc => ?_, fun S len N kp i1 i2 i3 hc => ?_⟩
    · simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact clash_dead hF hc.1 hc.2
    · simp [chk] at hc
  | grow k i1 i2 i3 n kids ih =>
    refine ⟨fun S len N kp j1 j2 j3 hc => ?_, fun S len N kp j1 j2 j3 hc => ?_⟩
    · simp only [chk, Bool.and_eq_true] at hc
      obtain ⟨⟨hg, hcov⟩, hk⟩ := hc
      intro idx hR j ho hrep _
      refine grow_dead hF hg (fun a b c ha hb hc' hm => ?_) (real_ext hR ho hrep)
      refine ih.2 _ _ _ _ _ _ _ hk a b c ?_
      have := List.all_eq_true.mp hcov a (List.mem_range.mpr ha)
      have := List.all_eq_true.mp this b (List.mem_range.mpr hb)
      have := List.all_eq_true.mp this c (List.mem_range.mpr hc')
      rw [hm] at this
      simpa using this
    · simp [chk] at hc
  | nil =>
    refine ⟨fun S len N kp i1 i2 i3 hc => ?_, fun S len N kp i1 i2 i3 _ a b c hk => ?_⟩
    · simp [chk] at hc
    · simp [kidsHave] at hk
  | cons a b c N1 N2 T1 T2 rest ih1 ih2 ihr =>
    refine ⟨fun S len N kp i1 i2 i3 hc => ?_, fun S len N kp i1 i2 i3 hc a' b' c' hk => ?_⟩
    · simp [chk] at hc
    · simp only [chk, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hkid, hT1⟩, hT2⟩, hrest⟩ := hc
      simp only [kidsHave, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
      rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩ | hk
      · exact ⟨N1, N2, hkid, ih1.1 _ _ _ _ _ _ _ hT1, ih2.1 _ _ _ _ _ _ _ hT2⟩
      · exact ihr.2 _ _ _ _ _ _ _ hrest a' b' c' hk

end sound

/-! ## Checking a tree node by node

`chk_grow` splits the check of a `grow` node into a Boolean part (the node itself and the leaves below its
entries, decided in the kernel) and the checks of the `grow` nodes below its entries (`Deep`), each proved as
its own theorem. -/

/-- the check of a leaf; `true` at a `grow` node -/
def leafChk (T : Tree) (S : ℕ → Mot) (len : ℕ) (N : Mot) (kp : ℕ) : Bool :=
  match T with
  | .grow _ _ _ _ _ _ => true
  | T => chk T true S len N kp 0 0 0

/-- the check of a list of entries, without the `grow` nodes below them -/
def shallow : Tree → (ℕ → Mot) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .nil, _, _, _, _, _, _ => true
  | .cons a b c N1 N2 T1 T2 rest, S, len, kp, i1, i2, i3 =>
      kidOK (S kp) i1 i2 i3 a b c N1 N2 && leafChk T1 S len N1 kp && leafChk T2 S len N2 kp &&
        shallow rest S len kp i1 i2 i3
  | _, _, _, _, _, _, _ => false

/-- the check of a `grow` node; `True` at a leaf -/
def GrowOK (T : Tree) (S : ℕ → Mot) (len : ℕ) (N : Mot) (kp : ℕ) : Prop :=
  match T with
  | .grow k i1 i2 i3 n kids => chk (.grow k i1 i2 i3 n kids) true S len N kp 0 0 0 = true
  | _ => True

/-- the checks of the `grow` nodes below a list of entries -/
def Deep : Tree → (ℕ → Mot) → ℕ → ℕ → Prop
  | .cons _ _ _ N1 N2 T1 T2 rest, S, len, kp => GrowOK T1 S len N1 kp ∧ GrowOK T2 S len N2 kp ∧ Deep rest S len kp
  | _, _, _, _ => True

theorem chk_of_leaf_grow {T : Tree} {S : ℕ → Mot} {len : ℕ} {N : Mot} {kp : ℕ} (h1 : leafChk T S len N kp = true)
    (h2 : GrowOK T S len N kp) : chk T true S len N kp 0 0 0 = true := by
  cases T with
  | grow k i1 i2 i3 n kids => exact h2
  | twin l => exact h1
  | clash l side p q t => exact h1
  | nil => exact h1
  | cons a b c N1 N2 T1 T2 rest => exact h1

theorem chk_kids (kids : Tree) {S : ℕ → Mot} {len kp i1 i2 i3 : ℕ} (N : Mot)
    (h1 : shallow kids S len kp i1 i2 i3 = true) (h2 : Deep kids S len kp) :
    chk kids false S len N kp i1 i2 i3 = true := by
  induction kids with
  | twin l => simp [shallow] at h1
  | clash l side p q t => simp [shallow] at h1
  | grow k j1 j2 j3 n kids _ => simp [shallow] at h1
  | nil => simp [chk]
  | cons a b c N1 N2 T1 T2 rest _ _ ihr =>
    simp only [shallow, Bool.and_eq_true] at h1
    obtain ⟨⟨⟨hk, l1⟩, l2⟩, hr⟩ := h1
    obtain ⟨g1, g2, gr⟩ := h2
    simp only [chk, Bool.and_eq_true]
    exact ⟨⟨⟨hk, chk_of_leaf_grow l1 g1⟩, chk_of_leaf_grow l2 g2⟩, ihr hr gr⟩

/-- **the check of a `grow` node from its Boolean part and the checks of the `grow` nodes below it** -/
theorem chk_grow {k i1 i2 i3 : ℕ} {n : Q3} {kids : Tree} {S : ℕ → Mot} {len : ℕ} {N : Mot} {kp j1 j2 j3 : ℕ}
    (h1 : (growOK k i1 i2 i3 n (len + 1) && coverOK kids i1 i2 i3 &&
      shallow kids (ext S len N) (len + 1) k i1 i2 i3) = true)
    (h2 : Deep kids (ext S len N) (len + 1) k) : chk (.grow k i1 i2 i3 n kids) true S len N kp j1 j2 j3 = true := by
  simp only [Bool.and_eq_true] at h1
  simp only [chk, Bool.and_eq_true]
  exact ⟨h1.1, chk_kids kids N h1.2 h2⟩

theorem deep_nil {S : ℕ → Mot} {len kp : ℕ} : Deep .nil S len kp := trivial

theorem deep_cons {a b c : ℕ} {N1 N2 : Mot} {T1 T2 rest : Tree} {S : ℕ → Mot} {len kp : ℕ}
    (g1 : GrowOK T1 S len N1 kp) (g2 : GrowOK T2 S len N2 kp) (gr : Deep rest S len kp) :
    Deep (.cons a b c N1 N2 T1 T2 rest) S len kp := ⟨g1, g2, gr⟩

theorem growOK_twin {l : ℕ} {S : ℕ → Mot} {len : ℕ} {N : Mot} {kp : ℕ} : GrowOK (.twin l) S len N kp := trivial

theorem growOK_clash {l : ℕ} {side : Bool} {p q : Q3} {t : ℚ} {S : ℕ → Mot} {len : ℕ} {N : Mot} {kp : ℕ} :
    GrowOK (.clash l side p q t) S len N kp := trivial

theorem growOK_grow {k i1 i2 i3 : ℕ} {n : Q3} {kids : Tree} {S : ℕ → Mot} {len : ℕ} {N : Mot} {kp : ℕ}
    (h : chk (.grow k i1 i2 i3 n kids) true S len N kp 0 0 0 = true) : GrowOK (.grow k i1 i2 i3 n kids) S len N kp := h

/-- a rational vector (short form for the generated tree) -/
def V (a b c : ℚ) : Q3 := ![a, b, c]

/-- a rational motion: the rows of the matrix, then the shift (short form for the generated tree) -/
def mkMot (a b c d e f g h i x y z : ℚ) : Mot := ⟨![![a, b, c], ![d, e, f], ![g, h, i]], ![x, y, z]⟩

/-- the identity motion -/
def idMot : Mot := ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩

theorem idMot_ortho : idMot.ortho = true := by decide +kernel

theorem idMot_mo (x : Space) : idMot.mo idMot_ortho x = x := by
  apply space_ext3 <;>
    simp [Mot.mo, Mot.motion_apply, Mot.linR_apply, idMot]

/-- **a checked tree for the first copy shows that the solid has no face-to-face tiling** -/
theorem not_tiles_of_chk {T : Tree} (hT : chk T true (fun _ => idMot) 0 idMot 0 0 0 0 = true) :
    ¬ TilesFaceToFace five := by
  rintro ⟨ι, g, hF⟩
  have hx : (0 : Space) ∈ ⋃ i, g i '' five := by rw [hF.1.2.2.1]; trivial
  obtain ⟨i0, _⟩ := mem_iUnion.mp hx
  refine (chk_sound (h := g i0) hF T).1 _ _ _ _ _ _ _ hT (fun _ => i0) (fun r hr => absurd hr (Nat.not_lt_zero r)) i0
    idMot_ortho (fun x => by rw [idMot_mo]) (fun hlt => absurd hlt (Nat.not_lt_zero _))

end TetrapakFive
