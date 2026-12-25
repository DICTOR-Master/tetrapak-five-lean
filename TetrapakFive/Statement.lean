module

public import Mathlib

@[expose] public section

/-!
# The five-tetrapak solid: the definitions of the statements (copied from Challenge.lean)

All the definitions of `Challenge.lean`, copied word for word, in the same order and context, in this one module
(`scripts/compare_statements.py` checks this).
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

/-! ## Rational vectors, and the cells of the tetrapak tiling (for `enum_le4`) -/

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

end TetrapakFive
