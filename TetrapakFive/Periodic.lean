module

public import TetrapakFive.Tiling
public import TetrapakFive.Faces

@[expose] public section

/-!
# A checked certificate gives a face-to-face tiling

`Cert.ftfOK` adds to the tiling certificate the contact test `touchAny` for every placed copy against every copy
and lattice shift within the reach. `Cert.faceToFace`: with `check` and `ftfOK` (both decided in the kernel) the
periodic family of copies is a face-to-face tiling (`IsFaceToFace`). Copies beyond the reach are disjoint.
-/

namespace TetrapakFive

open Set
open scoped Pointwise

theorem toSp_lit (a b d : ℚ) : toSp ![a, b, d] = !₂[(a : ℝ), b, d] := by
  ext i; fin_cases i <;> rfl

theorem cornerSet_nil : cornerSet [] = ∅ := by
  ext z; simp [cornerSet]

theorem cornerSet_cons (v : Q3) (L : List Q3) : cornerSet (v :: L) = insert (toSp v) (cornerSet L) := by
  ext z
  simp only [cornerSet, List.mem_cons, mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨u, hu | hu, rfl⟩
    · exact Or.inl (by rw [hu])
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨v, Or.inl rfl, rfl⟩
    · exact ⟨u, Or.inr hu, rfl⟩

namespace Cert

variable (c : Cert)

/-- the contact test for the `i`-th placed copy against all copies and lattice shifts within the reach -/
def ftfRow (i : Fin c.m) : Bool :=
  (List.finRange c.m).all fun j =>
    (rng c.reach).all fun a => (rng c.reach).all fun b => (rng c.reach).all fun d =>
      (i == j && a == 0 && b == 0 && d == 0) ||
        touchAny c.normals (c.copyL i) (shiftL (c.latQ ![a, b, d]) (c.copyL j))

/-- **the face-to-face check** -/
def ftfOK : Bool := (List.finRange c.m).all c.ftfRow

variable {c}

theorem pair_extreme (h : c.check = true) (hf : c.ftfOK = true) (i j : Fin c.m) {x : Fin 3 → ℤ}
    (hx : ¬ (i = j ∧ x = 0)) : IsExtreme ℝ (c.cell i) (c.cell i ∩ (c.lat x +ᵥ c.cell j)) := by
  rcases (c.cell i ∩ (c.lat x +ᵥ c.cell j)).eq_empty_or_nonempty with he | ⟨z, hzi, hzj⟩
  · rw [he]; exact isExtreme_empty _
  have hb := coeff_bound h hzi hzj
  have m : ∀ r, x r ∈ rng c.reach := fun r => mem_rng (hb r).1 (hb r).2
  have hs : c.ftfRow i = true := List.all_eq_true.mp hf i (List.mem_finRange i)
  unfold ftfRow at hs
  have hs := List.all_eq_true.mp hs j (List.mem_finRange j)
  have hs := List.all_eq_true.mp hs (x 0) (m 0)
  have hs := List.all_eq_true.mp hs (x 1) (m 1)
  have hs := List.all_eq_true.mp hs (x 2) (m 2)
  have e : (![x 0, x 1, x 2] : Fin 3 → ℤ) = x := by funext r; fin_cases r <;> rfl
  rw [e] at hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨hij, h0⟩, h1⟩, h2⟩ | hs
  · exact absurd ⟨hij, by funext r; fin_cases r <;> assumption⟩ hx
  · rw [cell, cell, ← toSp_latQ, vadd_hullL]
    exact (touchAny_sound hs).1

/-- **A checked certificate gives a face-to-face tiling of space by isometric copies of the piece.** -/
theorem faceToFace (h : c.check = true) (hf : c.ftfOK = true) :
    IsFaceToFace c.piece (fun p : Fin c.m × (Fin 3 → ℤ) => c.motion h p.1 p.2) := by
  refine ⟨tiles h, ?_⟩
  rintro ⟨k, x⟩ ⟨k', x'⟩ hne
  simp only [motion_image]
  have e : (c.lat x +ᵥ c.cell k) ∩ (c.lat x' +ᵥ c.cell k') =
      c.lat x +ᵥ (c.cell k ∩ (c.lat (x' - x) +ᵥ c.cell k')) := by
    rw [Set.vadd_set_inter, vadd_vadd, lat_sub, add_sub_cancel]
  rw [e]
  have hp := pair_extreme h hf k k' (x := x' - x)
    (by rintro ⟨rfl, h0⟩; exact hne (Prod.ext rfl (sub_eq_zero.mp h0).symm))
  have := isExtreme_image hp (AffineIsometryEquiv.constVAdd ℝ Space (c.lat x))
  rwa [AffineIsometryEquiv.coe_constVAdd, Set.image_vadd, Set.image_vadd] at this

/-- a certificate with both checks shows that its piece tiles space face to face -/
theorem tilesFaceToFace (h : c.check = true) (hf : c.ftfOK = true) : TilesFaceToFace c.piece :=
  ⟨_, _, faceToFace h hf⟩

end Cert

end TetrapakFive
