module

public import Mathlib
public import TetrapakFive.FiveTree
public import TetrapakFive.Complexes
public import TetrapakFive.SmallOne
public import TetrapakFive.SmallTwo
public import TetrapakFive.SmallThree
public import TetrapakFive.SmallFourA
public import TetrapakFive.SmallFourB
public import TetrapakFive.FiveTiles
public import TetrapakFive.Enum

@[expose] public section

/-!
# The five-tetrapak solid: a complex of five tetrapaks with no face-to-face tiling, and four smaller convex solids of tetrapaks that tile (proved)

**The tetrapak** (`tetrapak`) is Sommerville's tetrahedron No. 1, with corners `(0, 0, 0)`, `(0, 0, 2)`,
`(1, -1, 1)`, `(1, 1, 1)`. J. Akiyama and H. Seong ("Pentadral Complices", J. Inf. Process. 23 (2015) 246–251)
call a convex polyhedron a space-filler "if its copies fills the space in a face-to-face gluing manner", a
`P`-complex a convex polyhedron built from copies of `P` "in a face-to-face gluing manner", and `P` a seed if
every `P`-complex is a space-filler; their Conjecture 1 is "A tetrapak is a seed." J. W. G. Seamons gave a
convex complex of seven tetrapaks with no face-to-face tiling (Zenodo, doi:10.5281/zenodo.25468198). Here: a
convex complex of five tetrapaks with no face-to-face tiling, and face-to-face tilings by each of the convex
solids of one, two, three and four tetrapaks named below.

**Face to face, as stated here.** `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of isometries of
Euclidean 3-space: rotations, reflections and translations) says: `P` is a convex body (compact, convex, with
non-empty interior); the index type `ι` is countable; the copies `g i '' P` cover space; they have pairwise
disjoint interiors; and they are locally finite (every bounded set meets only finitely many copies).
`IsFaceToFace P g` adds: for any two different indices `i`, `j`, the set `g i '' P ∩ g j '' P` is an extreme
subset of `g i '' P` (Mathlib's `IsExtreme`: every open segment of the copy that meets the set has both end
points in it; the empty set is one). The condition holds for the pair `(j, i)` as well, so the common part is an
extreme subset of both copies. The convex extreme subsets of a convex polyhedron are its faces: the empty set, its
corners, edges and facets, and the polyhedron itself; that classical fact is not used and not proved here. So
`IsFaceToFace` says: two different copies are disjoint or meet in a whole common face of both (a corner, an edge
or a facet). `TilesFaceToFace P`: some such family exists (any index type, any isometries, mirror images
included).

**The five-tetrapak solid** `five` is the convex hull of `(0, 0, 0)`, `(0, 0, 2)`, `(1, ±1, ±1)`, `(2, 0, 0)`:
the tetrapak enlarged twice with three corners cut off through the midpoints of its edges. It is a convex body
(`five_convexBody`), the union of the five tetrahedra `piece1` to `piece5` (`five_union`), each an isometric copy
of the tetrapak (`pieces_tetrapak`), any two with disjoint interiors and meeting in a common face
(`pieces_faceToFace`); so it is a complex of five tetrapaks (`five_complex`). It has no face-to-face tiling
(`five_not_tilesFaceToFace`), with any isometric copies.

**The smaller solids.** `tetrapak`, `two`, `three`, `fourA`, `fourB` tile space face to face (periodic tilings),
and `two`, `three`, `fourA`, `fourB` are complexes of two, three, four and four tetrapaks
(`IsTetrapakComplex n X`: `X` is the union of `n` tetrapaks, any two with disjoint interiors and meeting in a
common face of both). That these five are, up to isometry, all convex complexes of at most four tetrapaks is an
exact computer enumeration; its finite part is `enum_le4` (every facet-connected set of at most four cells of the
tetrapak tiling containing the tetrapak, with convex union, is an image of one of the five), and the reduction to
it (a convex face-to-face complex lies in one copy of the tetrapak tiling) is not a statement of this file.
Without the face-to-face condition the five-tetrapak solid does tile space (`five_tiles`).

The definitions are in `TetrapakFive/Statement.lean` (word for word those of `Challenge.lean`).
-/

namespace TetrapakFive

open Set

/-- **the five-tetrapak solid is a convex body** -/
theorem five_convexBody : IsConvexBody five := by
  exact five_convexBody'

/-- **the five-tetrapak solid is the union of the five pieces** -/
theorem five_union : five = ⋃ i, pieces i := by
  exact five_union'

/-- **every piece is a tetrapak** -/
theorem pieces_tetrapak (i : Fin 5) : IsTetrapak (pieces i) := by
  exact pieces_tetrapak' i

/-- **two different pieces have disjoint interiors and meet in a common face** -/
theorem pieces_faceToFace (i j : Fin 5) (hij : i ≠ j) :
    Disjoint (interior (pieces i)) (interior (pieces j)) ∧ IsExtreme ℝ (pieces i) (pieces i ∩ pieces j) := by
  exact pieces_faceToFace' i j hij

/-- **the five-tetrapak solid is a complex of five tetrapaks** -/
theorem five_complex : IsTetrapakComplex 5 five := by
  exact five_complex'

/-- **the five-tetrapak solid has no face-to-face tiling** (any isometric copies, mirror images included) -/
theorem five_not_tilesFaceToFace : ¬ TilesFaceToFace five := by
  exact five_not_tiles

/-- **the tetrapak tiles space face to face** -/
theorem tetrapak_tilesFaceToFace : TilesFaceToFace tetrapak := by
  exact one_tiles

/-- **the convex solid of two tetrapaks tiles space face to face** -/
theorem two_tilesFaceToFace : TilesFaceToFace two := by
  exact two_tiles

/-- **the convex solid of three tetrapaks tiles space face to face** -/
theorem three_tilesFaceToFace : TilesFaceToFace three := by
  exact three_tiles

/-- **the first convex solid of four tetrapaks tiles space face to face** -/
theorem fourA_tilesFaceToFace : TilesFaceToFace fourA := by
  exact fourA_tiles

/-- **the second convex solid of four tetrapaks tiles space face to face** -/
theorem fourB_tilesFaceToFace : TilesFaceToFace fourB := by
  exact fourB_tiles

/-- **`two` is a complex of two tetrapaks** -/
theorem two_complex : IsTetrapakComplex 2 two := by
  exact two_complex'

/-- **`three` is a complex of three tetrapaks** -/
theorem three_complex : IsTetrapakComplex 3 three := by
  exact three_complex'

/-- **`fourA` is a complex of four tetrapaks** -/
theorem fourA_complex : IsTetrapakComplex 4 fourA := by
  exact fourA_complex'

/-- **`fourB` is a complex of four tetrapaks** -/
theorem fourB_complex : IsTetrapakComplex 4 fourB := by
  exact fourB_complex'

/-- **the five-tetrapak solid tiles space** (not face to face, by `five_not_tilesFaceToFace`) -/
theorem five_tiles : ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling five g := by
  exact five_tiles'

/-- **the convex sets of at most four cells of the tetrapak tiling**: a set of `n ≤ 4` cells built from the
tetrapak by adding, one at a time, a cell across a face of a cell already present (`seqs n`), whose union is
convex, is an isometric image of the tetrapak, `two`, `three`, `fourA` or `fourB` -/
theorem enum_le4 {n : ℕ} (hn : n ≤ 4) {S : List (List Q3)} (hS : S ∈ seqs n) (hc : Convex ℝ (unionS S)) :
    ∃ X ∈ ({tetrapak, two, three, fourA, fourB} : Set (Set Space)), ∃ g : Space ≃ᵃⁱ[ℝ] Space, unionS S = g '' X := by
  exact enum_le4' hn hS hc

end TetrapakFive
