module

public import TetrapakFive.EnumHints

@[expose] public section

/-!
# The convex sets of at most four cells of the tetrapak tiling (Proposition 3, the finite part)

`enum_le4'`: for `n ≤ 4`, a set of `n` cells of the tetrapak tiling built from the tetrapak by adding, one at a time,
a cell across a face of a cell already present (`seqs n`), whose union is convex, is an isometric image of the
tetrapak, `two`, `three`, `fourA` or `fourB`. Each of the `1 + 4 + 24 + 192` build orders is checked in the kernel
against its hint (`EnumHints.lean`): a midpoint of two corners outside every cell, or a motion carrying the cells of a
named solid onto its cells. The `192` orders of four cells are checked in eight blocks of `24`.

Not here: that the tetrapaks of a convex face-to-face complex are, after an isometry, cells of this tiling joined
through faces and containing the tetrapak.
-/

namespace TetrapakFive

theorem ok1 : allOK (seqs 1) hints1 = true := by decide +kernel
theorem ok2 : allOK (seqs 2) hints2 = true := by decide +kernel
theorem ok3 : allOK (seqs 3) hints3 = true := by decide +kernel
theorem ok4_0 : allOK ((seqs 4).take 24) (hints4.take 24) = true := by decide +kernel
theorem ok4_1 : allOK (((seqs 4).drop 24).take 24) ((hints4.drop 24).take 24) = true := by decide +kernel
theorem ok4_2 : allOK ((((seqs 4).drop 24).drop 24).take 24) (((hints4.drop 24).drop 24).take 24) = true := by decide +kernel
theorem ok4_3 : allOK (((((seqs 4).drop 24).drop 24).drop 24).take 24) ((((hints4.drop 24).drop 24).drop 24).take 24) = true := by decide +kernel
theorem ok4_4 : allOK ((((((seqs 4).drop 24).drop 24).drop 24).drop 24).take 24) (((((hints4.drop 24).drop 24).drop 24).drop 24).take 24) = true := by decide +kernel
theorem ok4_5 : allOK (((((((seqs 4).drop 24).drop 24).drop 24).drop 24).drop 24).take 24) ((((((hints4.drop 24).drop 24).drop 24).drop 24).drop 24).take 24) = true := by decide +kernel
theorem ok4_6 : allOK ((((((((seqs 4).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24) (((((((hints4.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24) = true := by decide +kernel
theorem ok4_7 : allOK (((((((((seqs 4).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24) ((((((((hints4.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24) = true := by decide +kernel
theorem ok4_end : allOK (((((((((seqs 4).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24) ((((((((hints4.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24) = true := by decide +kernel

theorem ok4 : allOK (seqs 4) hints4 = true :=
  allOK_split 24 ok4_0 (allOK_split 24 ok4_1 (allOK_split 24 ok4_2 (allOK_split 24 ok4_3 (allOK_split 24 ok4_4 (allOK_split 24 ok4_5 (allOK_split 24 ok4_6 (allOK_split 24 ok4_7 (ok4_end))))))))

/-- the counts: `1, 4, 24, 192` build orders of `1, 2, 3, 4` cells -/
theorem seqs_length : (seqs 1).length = 1 ∧ (seqs 2).length = 4 ∧ (seqs 3).length = 24 ∧ (seqs 4).length = 192 := by
  decide +kernel

/-- controls, which must fail: the first order of two cells is not `fourB` moved by the identity; a corner (the
midpoint of a corner with itself) is not outside every cell; and the 192 orders of four cells are not checked by
only 191 hints -/
theorem control_wrong_hints : decideH ((seqs 2).getD 0 []) (.mat 4 ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], 0⟩) = false ∧
    decideH ((seqs 2).getD 0 []) (.wit ![0, 0, 0] ![0, 0, 0]) = false ∧ allOK (seqs 4) (hints4.take 191) = false := by
  decide +kernel

/-- **Proposition 3, the finite part** -/
theorem enum_le4' {n : ℕ} (hn : n ≤ 4) {S : List (List Q3)} (hS : S ∈ seqs n) (hc : Convex ℝ (unionS S)) :
    ∃ X ∈ ({tetrapak, two, three, fourA, fourB} : Set (Set Space)), ∃ g : Space ≃ᵃⁱ[ℝ] Space, unionS S = g '' X := by
  have hd : Settled S := by
    interval_cases n
    · simp [seqs] at hS
    · exact allOK_sound ok1 S hS
    · exact allOK_sound ok2 S hS
    · exact allOK_sound ok3 S hS
    · exact allOK_sound ok4 S hS
  rcases hd with h | h
  · exact absurd hc h
  · exact h

end TetrapakFive
