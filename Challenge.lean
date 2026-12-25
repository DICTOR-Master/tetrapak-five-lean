module

public import Mathlib

@[expose] public section

/-!
# The five-tetrapak solid: a complex of five tetrapaks with no face-to-face tiling, and four smaller convex solids of tetrapaks that tile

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
-/

namespace TetrapakFive

open Set

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `P` is a convex body: compact, convex, with non-empty interior -/
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- **the isometric copies `g i '' P` tile space**: `P` is a convex body, the index type is countable, and the
copies cover space, have pairwise disjoint interiors, and are locally finite (every bounded set meets only
finitely many of them) -/
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

/-- **the copies `g i '' P` tile space face to face**: they tile space (`IsTiling`), and any two different
copies meet in an extreme subset of each of them (Mathlib's `IsExtreme`: a subset `F` of the copy `A` such that
every open segment of `A` that meets `F` has its end points in `F`). The meeting set of two convex copies is
convex, and the convex extreme subsets of a convex polyhedron are its faces (the empty set, corners, edges,
facets and the polyhedron itself); so this says: two different copies are disjoint or meet in a whole common
face of both -/
def IsFaceToFace {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsTiling P g ∧ ∀ i j, i ≠ j → IsExtreme ℝ (g i '' P) (g i '' P ∩ g j '' P)

/-- **`P` tiles space face to face**: some family of isometric copies of `P` (rotations, reflections and
translations, any index type) is a face-to-face tiling -/
def TilesFaceToFace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsFaceToFace P g

/-- the tetrapak (Sommerville's No. 1): edges `2` (two, opposite) and `√3` (four) -/
def tetrapak : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, -1, 1], !₂[1, 1, 1]}

/-- `T` is a tetrapak: an isometric copy of `tetrapak` -/
def IsTetrapak (T : Set Space) : Prop :=
  ∃ g : Space ≃ᵃⁱ[ℝ] Space, T = g '' tetrapak

/-- **`X` is a complex of `n` tetrapaks**: the union of `n` tetrapaks, any two of which have disjoint interiors
and meet in a common face of both (an extreme subset of each; the empty set counts) -/
def IsTetrapakComplex (n : ℕ) (X : Set Space) : Prop :=
  ∃ c : Fin n → Set Space, X = ⋃ i, c i ∧ (∀ i, IsTetrapak (c i)) ∧
    ∀ i j, i ≠ j → Disjoint (interior (c i)) (interior (c j)) ∧ IsExtreme ℝ (c i) (c i ∩ c j)

/-- the first piece: the corner piece -/
def piece1 : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, -1, 1], !₂[1, 1, 1]}

/-- the second piece (the four pieces 2 to 5 lie around the segment from `(0, 0, 0)` to `(2, 0, 0)`) -/
def piece2 : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, -1, -1], !₂[1, -1, 1], !₂[2, 0, 0]}

/-- the third piece -/
def piece3 : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, -1, -1], !₂[1, 1, -1], !₂[2, 0, 0]}

/-- the fourth piece -/
def piece4 : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, -1, 1], !₂[1, 1, 1], !₂[2, 0, 0]}

/-- the fifth piece -/
def piece5 : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, 1, -1], !₂[1, 1, 1], !₂[2, 0, 0]}

/-- the five pieces -/
def pieces : Fin 5 → Set Space := ![piece1, piece2, piece3, piece4, piece5]

/-- **the five-tetrapak solid**: the convex hull of seven points (the tetrapak enlarged twice, with three of
its corners cut off through the midpoints of the edges) -/
def five : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, -1, -1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[1, 1, 1], !₂[2, 0, 0]}

/-- the convex solid of two tetrapaks -/
def two : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, -1, 1], !₂[1, 1, 1], !₂[2, 0, 0]}

/-- the convex solid of three tetrapaks -/
def three : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, -1, -1], !₂[1, -1, 1], !₂[1, 1, 1], !₂[2, 0, 0]}

/-- the first convex solid of four tetrapaks -/
def fourA : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, -1, -1], !₂[1, 1, 1], !₂[2, -2, 0], !₂[2, 0, 0]}

/-- the second convex solid of four tetrapaks: the octahedron on the midpoints of the edges of the tetrapak
enlarged twice -/
def fourB : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1, -1, 1], !₂[1, 1, 1], !₂[2, 0, 0], !₂[2, 0, 2]}

-- END DEFINITIONS

/-- **the five-tetrapak solid is a convex body** -/
theorem five_convexBody : IsConvexBody five := by
  sorry

/-- **the five-tetrapak solid is the union of the five pieces** -/
theorem five_union : five = ⋃ i, pieces i := by
  sorry

/-- **every piece is a tetrapak** -/
theorem pieces_tetrapak (i : Fin 5) : IsTetrapak (pieces i) := by
  sorry

/-- **two different pieces have disjoint interiors and meet in a common face** -/
theorem pieces_faceToFace (i j : Fin 5) (hij : i ≠ j) :
    Disjoint (interior (pieces i)) (interior (pieces j)) ∧ IsExtreme ℝ (pieces i) (pieces i ∩ pieces j) := by
  sorry

/-- **the five-tetrapak solid is a complex of five tetrapaks** -/
theorem five_complex : IsTetrapakComplex 5 five := by
  sorry

/-- **the five-tetrapak solid has no face-to-face tiling** (any isometric copies, mirror images included) -/
theorem five_not_tilesFaceToFace : ¬ TilesFaceToFace five := by
  sorry

/-- **the tetrapak tiles space face to face** -/
theorem tetrapak_tilesFaceToFace : TilesFaceToFace tetrapak := by
  sorry

/-- **the convex solid of two tetrapaks tiles space face to face** -/
theorem two_tilesFaceToFace : TilesFaceToFace two := by
  sorry

/-- **the convex solid of three tetrapaks tiles space face to face** -/
theorem three_tilesFaceToFace : TilesFaceToFace three := by
  sorry

/-- **the first convex solid of four tetrapaks tiles space face to face** -/
theorem fourA_tilesFaceToFace : TilesFaceToFace fourA := by
  sorry

/-- **the second convex solid of four tetrapaks tiles space face to face** -/
theorem fourB_tilesFaceToFace : TilesFaceToFace fourB := by
  sorry

/-- **`two` is a complex of two tetrapaks** -/
theorem two_complex : IsTetrapakComplex 2 two := by
  sorry

/-- **`three` is a complex of three tetrapaks** -/
theorem three_complex : IsTetrapakComplex 3 three := by
  sorry

/-- **`fourA` is a complex of four tetrapaks** -/
theorem fourA_complex : IsTetrapakComplex 4 fourA := by
  sorry

/-- **`fourB` is a complex of four tetrapaks** -/
theorem fourB_complex : IsTetrapakComplex 4 fourB := by
  sorry

/-! ## Five tiles space without the face-to-face condition, and the cells of the tetrapak tiling -/

/-- rational vectors -/
abbrev Q3 := Fin 3 → ℚ

/-- a rational vector as a point of space -/
noncomputable def toSp (v : Q3) : Space := WithLp.toLp 2 fun i => (v i : ℝ)

/-- the rational dot product -/
def dotQ (n v : Q3) : ℚ := n 0 * v 0 + n 1 * v 1 + n 2 * v 2

/-- the rational cross product -/
def crossQ (u v : Q3) : Q3 := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- the points of a list of rational vectors -/
def cornerSet (L : List Q3) : Set Space := {z | ∃ v ∈ L, z = toSp v}

/-- the convex hull of a list of rational vectors -/
def hullL (L : List Q3) : Set Space := convexHull ℝ (cornerSet L)

/-- **the five-tetrapak solid tiles space** (not face to face, by `five_not_tilesFaceToFace`) -/
theorem five_tiles : ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling five g := by
  sorry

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

/-- **the convex sets of at most four cells of the tetrapak tiling**: a set of `n ≤ 4` cells built from the
tetrapak by adding, one at a time, a cell across a face of a cell already present (`seqs n`), whose union is
convex, is an isometric image of the tetrapak, `two`, `three`, `fourA` or `fourB` -/
theorem enum_le4 {n : ℕ} (hn : n ≤ 4) {S : List (List Q3)} (hS : S ∈ seqs n) (hc : Convex ℝ (unionS S)) :
    ∃ X ∈ ({tetrapak, two, three, fourA, fourB} : Set (Set Space)), ∃ g : Space ≃ᵃⁱ[ℝ] Space, unionS S = g '' X := by
  sorry

end TetrapakFive
