module

public import TetrapakFive.Solid

@[expose] public section

/-!
# Isometries with three given values

* `fix3`: an isometry of space that fixes three points `A B C`, not on a line, is the identity or the mirror
  reflection in their plane.
* `rigid2`: an isometry that agrees with two different rational motions at three rational points, not on a line,
  is one of the two motions.

The proofs are polynomial identities on coordinates (`alg1`, `alg2`, `alg3`).
-/

namespace TetrapakFive

open Set

/-- the squared distance in coordinates -/
noncomputable def sqd (x y : Space) : ℝ := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2

theorem dist_sq (x y : Space) : dist x y ^ 2 = sqd x y := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Fin.sum_univ_three, sqd, Real.dist_eq, sq_abs]

theorem sqd_map (k : Space ≃ᵃⁱ[ℝ] Space) (x y : Space) : sqd (k x) (k y) = sqd x y := by
  rw [← dist_sq, ← dist_sq, k.dist_map]

theorem toSp_inj {u v : Q3} (h : toSp u = toSp v) : u = v := by
  funext i
  have := congrArg (fun z : Space => z i) h
  simp only [toSp_apply] at this
  exact_mod_cast this

section alg

variable (X0 X1 X2 Y0 Y1 Y2 u0 u1 u2 v0 v1 v2 : ℝ)

local notation "ω0" => (u1 * v2 - u2 * v1)
local notation "ω1" => (u2 * v0 - u0 * v2)
local notation "ω2" => (u0 * v1 - u1 * v0)
local notation "ΩΩ" => (ω0 * ω0 + ω1 * ω1 + ω2 * ω2)
local notation "σσ" => (X0 * ω0 + X1 * ω1 + X2 * ω2)
local notation "μμ" => ((Y0 - X0) * ω0 + (Y1 - X1) * ω1 + (Y2 - X2) * ω2)

/-- a point `Y` at the same distances as `X` from `0`, `u` and `v` is `X` or its mirror image in their plane -/
theorem alg1 (hW : ΩΩ ≠ 0) (hA : Y0 ^ 2 + Y1 ^ 2 + Y2 ^ 2 = X0 ^ 2 + X1 ^ 2 + X2 ^ 2)
    (hB : (Y0 - u0) ^ 2 + (Y1 - u1) ^ 2 + (Y2 - u2) ^ 2 = (X0 - u0) ^ 2 + (X1 - u1) ^ 2 + (X2 - u2) ^ 2)
    (hC : (Y0 - v0) ^ 2 + (Y1 - v1) ^ 2 + (Y2 - v2) ^ 2 = (X0 - v0) ^ 2 + (X1 - v1) ^ 2 + (X2 - v2) ^ 2) :
    (Y0 = X0 ∧ Y1 = X1 ∧ Y2 = X2) ∨
      (ΩΩ * (Y0 - X0) = -2 * σσ * ω0 ∧ ΩΩ * (Y1 - X1) = -2 * σσ * ω1 ∧ ΩΩ * (Y2 - X2) = -2 * σσ * ω2) := by
  have heu : (Y0 - X0) * u0 + (Y1 - X1) * u1 + (Y2 - X2) * u2 = 0 := by linear_combination (hA - hB) / 2
  have hev : (Y0 - X0) * v0 + (Y1 - X1) * v1 + (Y2 - X2) * v2 = 0 := by linear_combination (hA - hC) / 2
  have h0 : ΩΩ * (Y0 - X0) = μμ * ω0 := by
    linear_combination (ω1 * u2 - ω2 * u1) * hev - (ω1 * v2 - ω2 * v1) * heu
  have h1 : ΩΩ * (Y1 - X1) = μμ * ω1 := by
    linear_combination (ω2 * u0 - ω0 * u2) * hev - (ω2 * v0 - ω0 * v2) * heu
  have h2 : ΩΩ * (Y2 - X2) = μμ * ω2 := by
    linear_combination (ω0 * u1 - ω1 * u0) * hev - (ω0 * v1 - ω1 * v0) * heu
  have hn : 2 * ((Y0 - X0) * X0 + (Y1 - X1) * X1 + (Y2 - X2) * X2) +
      ((Y0 - X0) ^ 2 + (Y1 - X1) ^ 2 + (Y2 - X2) ^ 2) = 0 := by linear_combination hA
  have key : ΩΩ * (μμ * (2 * σσ + μμ)) = 0 := by
    linear_combination ΩΩ ^ 2 * hn - (ΩΩ * (Y0 - X0) + μμ * ω0 + 2 * ΩΩ * X0) * h0 -
      (ΩΩ * (Y1 - X1) + μμ * ω1 + 2 * ΩΩ * X1) * h1 - (ΩΩ * (Y2 - X2) + μμ * ω2 + 2 * ΩΩ * X2) * h2
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hW
  rcases mul_eq_zero.mp h with h | h
  · left
    rw [h, zero_mul] at h0 h1 h2
    have e0 := (mul_eq_zero.mp h0).resolve_left hW
    have e1 := (mul_eq_zero.mp h1).resolve_left hW
    have e2 := (mul_eq_zero.mp h2).resolve_left hW
    exact ⟨by linarith, by linarith, by linarith⟩
  · right
    have hm : μμ = -2 * σσ := by linarith
    rw [hm] at h0 h1 h2
    exact ⟨h0, h1, h2⟩

/-- a mirror image `Y` of `X` at the same distance as `X` from the point `ω` off the plane is `X` -/
theorem alg2 (hW : ΩΩ ≠ 0) (h0 : ΩΩ * (Y0 - X0) = -2 * σσ * ω0) (h1 : ΩΩ * (Y1 - X1) = -2 * σσ * ω1)
    (h2 : ΩΩ * (Y2 - X2) = -2 * σσ * ω2)
    (hD : (Y0 - ω0) ^ 2 + (Y1 - ω1) ^ 2 + (Y2 - ω2) ^ 2 = (X0 - ω0) ^ 2 + (X1 - ω1) ^ 2 + (X2 - ω2) ^ 2) :
    Y0 = X0 ∧ Y1 = X1 ∧ Y2 = X2 := by
  have key : 4 * σσ * ΩΩ ^ 2 = 0 := by
    linear_combination ΩΩ ^ 2 * hD - (2 * ΩΩ * (X0 - ω0) + ΩΩ * (Y0 - X0) - 2 * σσ * ω0) * h0 -
      (2 * ΩΩ * (X1 - ω1) + ΩΩ * (Y1 - X1) - 2 * σσ * ω1) * h1 -
      (2 * ΩΩ * (X2 - ω2) + ΩΩ * (Y2 - X2) - 2 * σσ * ω2) * h2
  have hs : σσ = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · exact absurd h (pow_ne_zero 2 hW)
  rw [hs] at h0 h1 h2
  simp only [mul_zero, zero_mul] at h0 h1 h2
  have e0 := (mul_eq_zero.mp h0).resolve_left hW
  have e1 := (mul_eq_zero.mp h1).resolve_left hW
  have e2 := (mul_eq_zero.mp h2).resolve_left hW
  exact ⟨by linarith, by linarith, by linarith⟩

/-- a point at the same distance from `ω` and `-ω` lies in the plane -/
theorem alg3 (hD : (X0 + ω0) ^ 2 + (X1 + ω1) ^ 2 + (X2 + ω2) ^ 2 = (X0 - ω0) ^ 2 + (X1 - ω1) ^ 2 + (X2 - ω2) ^ 2) :
    σσ = 0 := by linear_combination hD / 4

end alg

/-- the normal vector `(B - A) × (C - A)` of the plane `A B C` -/
noncomputable def wv (A B C : Space) : Fin 3 → ℝ :=
  ![(B 1 - A 1) * (C 2 - A 2) - (B 2 - A 2) * (C 1 - A 1), (B 2 - A 2) * (C 0 - A 0) - (B 0 - A 0) * (C 2 - A 2),
    (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)]

/-- its squared length -/
noncomputable def wW (A B C : Space) : ℝ := wv A B C 0 * wv A B C 0 + wv A B C 1 * wv A B C 1 + wv A B C 2 * wv A B C 2

/-- the height of `x` over the plane, times the length of the normal vector -/
noncomputable def ws (A B C x : Space) : ℝ :=
  (x 0 - A 0) * wv A B C 0 + (x 1 - A 1) * wv A B C 1 + (x 2 - A 2) * wv A B C 2

/-- `y` is the mirror image of `x` in the plane `A B C` -/
def Mir (A B C x y : Space) : Prop :=
  wW A B C * (y 0 - x 0) = -2 * ws A B C x * wv A B C 0 ∧ wW A B C * (y 1 - x 1) = -2 * ws A B C x * wv A B C 1 ∧
    wW A B C * (y 2 - x 2) = -2 * ws A B C x * wv A B C 2

/-- the point `A + (B - A) × (C - A)` off the plane -/
noncomputable def offPt (A B C : Space) : Space := WithLp.toLp 2 fun i => A i + wv A B C i

variable {A B C : Space} {k : Space ≃ᵃⁱ[ℝ] Space}

theorem fix3_point (hA : k A = A) (hB : k B = B) (hC : k C = C) (hW : wW A B C ≠ 0) (x : Space) :
    k x = x ∨ Mir A B C x (k x) := by
  have eA := sqd_map k x A
  have eB := sqd_map k x B
  have eC := sqd_map k x C
  rw [hA] at eA; rw [hB] at eB; rw [hC] at eC
  simp only [sqd] at eA eB eC
  rcases alg1 (x 0 - A 0) (x 1 - A 1) (x 2 - A 2) (k x 0 - A 0) (k x 1 - A 1) (k x 2 - A 2) (B 0 - A 0) (B 1 - A 1)
    (B 2 - A 2) (C 0 - A 0) (C 1 - A 1) (C 2 - A 2) hW eA (by linear_combination eB) (by linear_combination eC)
    with ⟨e0, e1, e2⟩ | ⟨r0, r1, r2⟩
  · exact Or.inl (space_ext3 (by linarith) (by linarith) (by linarith))
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · have : k x 0 - A 0 - (x 0 - A 0) = k x 0 - x 0 := by ring
      rw [this] at r0; exact r0
    · have : k x 1 - A 1 - (x 1 - A 1) = k x 1 - x 1 := by ring
      rw [this] at r1; exact r1
    · have : k x 2 - A 2 - (x 2 - A 2) = k x 2 - x 2 := by ring
      rw [this] at r2; exact r2

/-- **an isometry fixing three points not on a line is the identity or the mirror reflection in their plane** -/
theorem fix3 (hA : k A = A) (hB : k B = B) (hC : k C = C) (hW : wW A B C ≠ 0) :
    (∀ x, k x = x) ∨ (∀ x, Mir A B C x (k x)) := by
  have d0 : offPt A B C 0 = A 0 + wv A B C 0 := rfl
  have d1 : offPt A B C 1 = A 1 + wv A B C 1 := rfl
  have d2 : offPt A B C 2 = A 2 + wv A B C 2 := rfl
  rcases fix3_point hA hB hC hW (offPt A B C) with hD | ⟨m0, m1, m2⟩
  · left
    intro x
    rcases fix3_point hA hB hC hW x with h | ⟨r0, r1, r2⟩
    · exact h
    · have eD := sqd_map k x (offPt A B C)
      rw [hD] at eD
      simp only [sqd, d0, d1, d2] at eD
      obtain ⟨e0, e1, e2⟩ := alg2 (x 0 - A 0) (x 1 - A 1) (x 2 - A 2) (k x 0 - A 0) (k x 1 - A 1) (k x 2 - A 2)
        (B 0 - A 0) (B 1 - A 1) (B 2 - A 2) (C 0 - A 0) (C 1 - A 1) (C 2 - A 2) hW
        (by have : k x 0 - A 0 - (x 0 - A 0) = k x 0 - x 0 := by ring
            rw [this]; exact r0)
        (by have : k x 1 - A 1 - (x 1 - A 1) = k x 1 - x 1 := by ring
            rw [this]; exact r1)
        (by have : k x 2 - A 2 - (x 2 - A 2) = k x 2 - x 2 := by ring
            rw [this]; exact r2)
        (by simp only [wv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at eD
            linear_combination eD)
      exact space_ext3 (by linarith) (by linarith) (by linarith)
  · right
    have sD : ws A B C (offPt A B C) = wW A B C := by
      simp only [ws, wW, d0, d1, d2]; ring
    rw [sD] at m0 m1 m2
    have k0 : k (offPt A B C) 0 = A 0 - wv A B C 0 := by
      apply mul_left_cancel₀ hW; rw [d0] at m0; linear_combination m0
    have k1 : k (offPt A B C) 1 = A 1 - wv A B C 1 := by
      apply mul_left_cancel₀ hW; rw [d1] at m1; linear_combination m1
    have k2 : k (offPt A B C) 2 = A 2 - wv A B C 2 := by
      apply mul_left_cancel₀ hW; rw [d2] at m2; linear_combination m2
    intro x
    rcases fix3_point hA hB hC hW x with h | h
    · have eD := sqd_map k x (offPt A B C)
      rw [h] at eD
      simp only [sqd, d0, d1, d2, k0, k1, k2] at eD
      have hs : ws A B C x = 0 := by
        have := alg3 (x 0 - A 0) (x 1 - A 1) (x 2 - A 2) (B 0 - A 0) (B 1 - A 1) (B 2 - A 2) (C 0 - A 0) (C 1 - A 1)
          (C 2 - A 2)
          (by simp only [wv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at eD
              linear_combination eD)
        exact this
      rw [h]
      refine ⟨?_, ?_, ?_⟩ <;> rw [hs] <;> ring
    · exact h

/-- **an isometry agreeing with two different rational motions at three rational points not on a line is one of
the two motions** -/
theorem rigid2 (G : Space ≃ᵃⁱ[ℝ] Space) (N1 N2 : Mot) (h1 : N1.ortho = true) (h2 : N2.ortho = true) (a b c : Q3)
    (hw : dotQ (crossQ (b - a) (c - a)) (crossQ (b - a) (c - a)) ≠ 0)
    (ga : G (toSp a) = toSp (N1.apQ a)) (gb : G (toSp b) = toSp (N1.apQ b)) (gc : G (toSp c) = toSp (N1.apQ c))
    (ea : N2.apQ a = N1.apQ a) (eb : N2.apQ b = N1.apQ b) (ec : N2.apQ c = N1.apQ c)
    (hd : N1.apQ (a + crossQ (b - a) (c - a)) ≠ N2.apQ (a + crossQ (b - a) (c - a))) :
    (∀ x, G x = N1.mo h1 x) ∨ (∀ x, G x = N2.mo h2 x) := by
  have hW : wW (toSp a) (toSp b) (toSp c) ≠ 0 := by
    have e : wW (toSp a) (toSp b) (toSp c) =
        ((dotQ (crossQ (b - a) (c - a)) (crossQ (b - a) (c - a)) : ℚ) : ℝ) := by
      simp only [wW, wv, dotQ, crossQ, toSp_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast; ring
    rw [e]; exact_mod_cast hw
  have f1 : ∀ v : Q3, G (toSp v) = toSp (N1.apQ v) → (G.trans (N1.mo h1).symm) (toSp v) = toSp v := by
    intro v hv
    rw [AffineIsometryEquiv.coe_trans, Function.comp_apply, hv, ← N1.mo_toSp h1, AffineIsometryEquiv.symm_apply_apply]
  have f2 : ∀ v : Q3, N2.apQ v = N1.apQ v → ((N2.mo h2).trans (N1.mo h1).symm) (toSp v) = toSp v := by
    intro v hv
    rw [AffineIsometryEquiv.coe_trans, Function.comp_apply, N2.mo_toSp h2, hv, ← N1.mo_toSp h1,
      AffineIsometryEquiv.symm_apply_apply]
  have K2 : ∀ x, Mir (toSp a) (toSp b) (toSp c) x (((N2.mo h2).trans (N1.mo h1).symm) x) := by
    rcases fix3 (f2 a ea) (f2 b eb) (f2 c ec) hW with h | h
    · exfalso
      apply hd
      have := h (toSp (a + crossQ (b - a) (c - a)))
      rw [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.symm_apply_eq, N2.mo_toSp h2,
        N1.mo_toSp h1] at this
      exact (toSp_inj this).symm
    · exact h
  rcases fix3 (f1 a ga) (f1 b gb) (f1 c gc) hW with h | h
  · left
    intro x
    have := h x
    rwa [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.symm_apply_eq] at this
  · right
    intro x
    obtain ⟨p0, p1, p2⟩ := h x
    obtain ⟨q0, q1, q2⟩ := K2 x
    have e : (G.trans (N1.mo h1).symm) x = ((N2.mo h2).trans (N1.mo h1).symm) x :=
      space_ext3 (by have := mul_left_cancel₀ hW (p0.trans q0.symm); linarith)
        (by have := mul_left_cancel₀ hW (p1.trans q1.symm); linarith)
        (by have := mul_left_cancel₀ hW (p2.trans q2.symm); linarith)
    rw [AffineIsometryEquiv.coe_trans, AffineIsometryEquiv.coe_trans, Function.comp_apply, Function.comp_apply] at e
    exact (N1.mo h1).symm.injective e

end TetrapakFive
