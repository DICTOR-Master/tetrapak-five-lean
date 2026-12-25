module

public import TetrapakFive.FiveTilesSep

@[expose] public section

/-!
# The five-tetrapak solid tiles space (not face to face)

A periodic tiling by 6 copies of `five` in each period (mirror images included), given as a certificate (`Cert`)
whose check `Cert.check` is decided in the kernel; `Cert.tiles` makes it a tiling of space. By Theorem 1
(`five_not_tilesFaceToFace`) no tiling by copies of `five` is face to face, this one included.
Found by an exact cover search of the cells of the tetrapak tiling (scripts/five_tile.py); written by
scripts/gen_five_tiling.py.
-/

namespace TetrapakFive

open Set

theorem fiveT_sep (i j : Fin fiveTCert.m) : fiveTSep i j = true := by
  obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
  change i < 6 at hi; change j < 6 at hj
  interval_cases i <;> interval_cases j
  exacts [fiveT_0_0, fiveT_0_1, fiveT_0_2, fiveT_0_3, fiveT_0_4, fiveT_0_5, fiveT_1_0, fiveT_1_1, fiveT_1_2, fiveT_1_3, fiveT_1_4, fiveT_1_5, fiveT_2_0, fiveT_2_1, fiveT_2_2, fiveT_2_3, fiveT_2_4, fiveT_2_5, fiveT_3_0, fiveT_3_1, fiveT_3_2, fiveT_3_3, fiveT_3_4, fiveT_3_5, fiveT_4_0, fiveT_4_1, fiveT_4_2, fiveT_4_3, fiveT_4_4, fiveT_4_5, fiveT_5_0, fiveT_5_1, fiveT_5_2, fiveT_5_3, fiveT_5_4, fiveT_5_5]

theorem fiveTCert_check : fiveTCert.check = true :=
  Cert.check_of_rows fiveT_base fun i => List.all_eq_true.mpr fun j _ => fiveT_sep i j

theorem fiveTCert_piece : fiveTCert.piece = five := by
  simp only [Cert.piece, hullL, fiveTCert, fiveTCorners, five, cornerSet_cons, cornerSet_nil, toSp_lit,
    insert_empty_eq]
  push_cast
  rfl

/-- **the five-tetrapak solid tiles space**: copies of it (isometric images, mirror images included) cover space
and have pairwise disjoint interiors, locally finitely -/
theorem five_tiles' : ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling five g :=
  ⟨_, _, fiveTCert_piece ▸ Cert.tiles fiveTCert_check⟩

end TetrapakFive
