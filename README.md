# The five-tetrapak solid (Lean 4)

DICTO · a convex complex of five tetrapaks with no face-to-face tiling · with Claude (Anthropic).

Paper: DICTO, "The Five-Tetrapak Solid", Version 1, 26 December 2026, doi:10.5281/zenodo.25641966.

The tetrapak is Sommerville's tetrahedron No. 1 (corners `(0, 0, 0)`, `(0, 0, 2)`, `(1, -1, 1)`, `(1, 1, 1)`).
J. Akiyama and H. Seong ("Pentadral Complices", J. Inf. Process. 23 (2015) 246–251, doi:10.2197/ipsjjip.23.246)
conjectured that every convex polyhedron built face to face from tetrapaks fills space face to face
("Conjecture 1: A tetrapak is a seed"). J. W. G. Seamons disproved it with a convex complex of seven tetrapaks
(Zenodo, doi:10.5281/zenodo.25468198). This repository proves in Lean:

* the convex hull `five` of `(0, 0, 0)`, `(0, 0, 2)`, `(1, ±1, ±1)`, `(2, 0, 0)` is a complex of five tetrapaks
  and has no face-to-face tiling by isometric copies (mirror images allowed);
* the tetrapak and the four convex solids `two`, `three`, `fourA`, `fourB` of two, three and four tetrapaks
  tile space face to face, and the four are complexes of tetrapaks;
* `five` tiles space when the face-to-face condition is dropped (`five_tiles`);
* every set of at most four cells built from the tetrapak one cell at a time across faces, with convex union, is an
  isometric image of one of the five smaller solids (`enum_le4`; the reduction of an arbitrary complex to such a set
  is not in Lean).

Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. No `sorry` outside `Challenge.lean`, no `native_decide`, no `axiom`;
axioms `propext`, `Classical.choice`, `Quot.sound` only (`checks/Axioms.lean`).

## The face-to-face predicate

`IsTiling P g`: `P` is compact and convex with non-empty interior; the index type is countable; the isometric
copies `g i '' P` cover space, have pairwise disjoint interiors and are locally finite.

`IsFaceToFace P g`: `IsTiling P g`, and for any two different indices `i`, `j` the set `g i '' P ∩ g j '' P` is
an extreme subset of `g i '' P` (Mathlib's `IsExtreme`; the empty set is one). Applied to `(j, i)` it is an
extreme subset of the other copy too.

`TilesFaceToFace P`: some family of isometries (any index type; rotations, reflections, translations) is a
face-to-face tiling.

What this does and does not say:

* The convex extreme subsets of a convex polyhedron are exactly its faces (empty set, corners, edges, facets,
  the whole polyhedron). This classical fact is not proved here and is not used by the proofs; it is what makes
  the predicate read "two different copies are disjoint or meet in a whole common face of both".
* Two copies may meet in a corner or an edge only; a facet of a copy need not be a whole facet of one
  neighbour by definition, but it follows: a neighbour across a facet contains a point inside the facet, and an
  extreme subset through such a point contains the facet. (The proof uses this only for three corners of a facet,
  `extreme_centroid`; the general statement is not a Lean statement.)
* Countability of the index type and local finiteness are conditions of `IsTiling`, so
  `five_not_tilesFaceToFace` excludes the face-to-face tilings that satisfy them. Any family of congruent copies
  of a convex body with pairwise disjoint interiors satisfies both (disjoint open sets in a separable space; a
  volume count); that is not proved here.
* Two different indices with the same copy are excluded by the disjoint interiors of `IsTiling`.
* The predicate is the usual one for tilings by convex polyhedra (any two tiles meet in a common face or not
  at all). Akiyama and Seong give no formal definition beyond "in a face-to-face gluing manner".
* `IsTetrapakComplex n X` asks that the `n` tetrapaks have union `X`, pairwise disjoint interiors and pairwise
  common faces. It does not state that the cells are joined through facets; the solids here are convex.

## Compared statements (`Challenge.lean`, `Solution.lean`, `comparator.json`: 17 theorems)

* `five_convexBody`, `five_union`, `pieces_tetrapak`, `pieces_faceToFace`, `five_complex`: the solid and its five
  pieces, in rational coordinates.
* `five_not_tilesFaceToFace : ¬ TilesFaceToFace five`.
* `tetrapak_tilesFaceToFace`, `two_tilesFaceToFace`, `three_tilesFaceToFace`, `fourA_tilesFaceToFace`,
  `fourB_tilesFaceToFace`.
* `two_complex`, `three_complex`, `fourA_complex`, `fourB_complex`.
* `five_tiles`: `five` tiles space (`IsTiling`, no face-to-face condition); periodic, 6 copies per period, lattice
  (2,0,0), (0,2,0), (1,1,5) (`FiveTiles.lean`, certificate written by `scripts/gen_five_tiling.py`, which uses the
  basis (2,2,0), (1,1,5), (1,-1,5) of the same lattice: reach 3; 12,342 ordered pairs of copies and 120 ordered pairs of tetrahedra within a copy separated). By
  `five_not_tilesFaceToFace` the tiling is not face to face.
* `enum_le4`: every set of at most four cells of the tetrapak tiling built from the tetrapak by adding, one at a
  time, a cell across a face of a cell present (`seqs n`: 1, 4, 24, 192 build orders) whose union is convex is an
  isometric image of `tetrapak`, `two`, `three`, `fourA` or `fourB` (`Enum.lean`, each case decided in the kernel).
  The cells are those generated from the tetrapak by reflecting a corner in the plane of the other three (`nbrs`);
  that these are the cells of the tetrapak tiling is not a Lean statement.

Not a Lean statement: the reduction from an arbitrary convex face-to-face complex of at most four tetrapaks to
`enum_le4`, namely that its tetrapaks are, after one isometry, cells of the tetrapak tiling joined through faces and
containing the tetrapak (a tetrapak glued to another across a whole face is the cell of the tiling across that face).
It needs a formal theory of polyhedral dissections, not built here. That `tetrapak`, `two`, `three`, `fourA`, `fourB`
are all convex complexes of at most four tetrapaks, and so that five is the least number of tetrapaks in a convex
complex with no face-to-face tiling, rests on this reduction together with `enum_le4`.

## The proof that `five` has no face-to-face tiling

Suppose a face-to-face tiling. Move it so that one tile is `five` itself.

1. `Neighbour.lean`: take three corners of a tile on one supporting plane. Their centroid lies in the closure
   of the complement of the tile, so another tile contains it (`exists_neighbour`: covering, local finiteness,
   closed tiles). Since the common part is an extreme subset of the first tile, it contains the three corners
   (`extreme_centroid`); they are corners of the first tile (`corner_extreme`) and so corners of the neighbour
   (`corner_of_neighbour`, `extremePoints_five_image`).
2. `Rigid.lean`: an isometry of space with given values at three points not on a line is one of two maps, mirror
   images of each other in the plane of the three points (`fix3`, `rigid2`; polynomial identities on
   coordinates). So the neighbour is one of finitely many copies given by rational motions: for each triple of
   corners of the solid at the right distances, two motions.
3. `Tree.lean`: a case tree. A `grow` node names a placed copy and three corners of the solid on one supporting
   plane of it (`growOK`), and lists every triple of corners at the same distances (`coverOK`, all 7 x 7 x 7
   triples) with the two motions (`kidOK`: both are isometries, both send the triple to the three corners, the
   triple is not on a line, and the two differ at a point off the plane). Each motion is refuted by a `twin`
   leaf, by a `clash` leaf or by a further `grow` node. `twin`: the copy is the same set as the copy whose
   neighbour is sought, or the same set as another placed copy under a different motion; two different tiles
   are different sets (`tiles_ne`, from the disjoint interiors) and one tile has one motion (`twin_dead`).
   `clash`: two rational points `p`, `q` of one copy and a point of the open segment `pq` in both copies, with
   `p` outside the other copy, so the common part is not an extreme subset (`clash_sound`, `clash_dead`).
   `grow_dead` is the step at a `grow` node; `chk` checks a tree; `chk_sound` (induction on the tree) and
   `not_tiles_of_chk` prove that a checked tree refutes every face-to-face tiling.
4. `FiveTree1.lean` to `FiveTree12.lean`, `FiveTree.lean`: the tree (141 `grow` nodes, 5884 leaves), found by
   `scripts/gen_tree.py` in exact rational arithmetic. The generator only grows at facets through the corner `(0, 0, 0)` of the
   first copy (a property of how the tree was found; the Lean check does not depend on it): the copies around that
   corner cannot be completed. Each `grow` node has its own theorem, whose Boolean part is
   decided in the kernel (`decide +kernel`).

## The tilings and complexes

* `Faces.lean`, `Periodic.lean`: the tiling certificate `Cert` of DICTO's Goldberg entries (rational motions,
  period lattice, separating normals, volume count; modules `Basic`, `Volume`, `Cert`, `Tiling` copied from
  DICTO's entry PALOMAR-2026-12-06-000062, with the namespace changed, the theorem `Cert.fillsSpace`, not
  used here, removed, and the definitions `Q3`, `toSp`, `dotQ`, `crossQ`, `cornerSet`, `hullL` moved to
  `Statement.lean`) is extended
  by `Cert.ftfOK`: for every two copies within reach a plane that separates them strictly or carries the same
  corners of both (`touchAny`, `touchAny_sound`). `Cert.faceToFace`: a checked certificate is a face-to-face
  tiling.
* `SmallOne.lean` … `SmallFourB.lean`: the certificates (6, 6, 2, 6, 3 copies per period), written by
  `scripts/gen_small.py` from the tilings found by exact search (`scripts/data/results_q3.json`: corners, cells,
  period lattice and placements of each solid).
* `Solid.lean`: `five` by its seven facet inequalities, as the union of its five pieces.
* `FiveTiles.lean`: the periodic tiling of `five` without the face-to-face condition (`scripts/five_tile.py`, needs
  `python-sat`: exact
  cover by SAT over copies of `five` laid on cells of the tetrapak tiling, periodic under sublattices of index 5, 10, …;
  index 5 gives `scripts/data/five_sol.json`; `scripts/gen_five_tiling.py scripts scripts/data/five_sol.json
  TetrapakFive` writes `FiveTilesSep.lean`, the certificate and its 36 separation checks, and `FiveTiles.lean`). `EnumCore.lean`, `EnumHints.lean`, `Enum.lean`: `enum_le4`
  (the hints, one per build order, written by `scripts/gen_enum_hints.py`).
* `Complex.lean`, `Complexes.lean`: the cells of `two`, `three`, `fourA`, `fourB` (`scripts/gen_complex.py`,
  from the same data file).

## Build

```
lake exe cache get
lake build
lake env lean checks/Axioms.lean
python3 scripts/compare_statements.py Challenge.lean Solution.lean .
```

The certificates `SmallTwo` and `SmallFourA` need about 11 GB of memory each.

## Sources and credit

* J. Akiyama, H. Seong, "Pentadral Complices", Journal of Information Processing 23 (3) (2015) 246–251: the
  tetrapak, seeds, Conjecture 1.
* J. W. G. Seamons, "A Seven-Piece Counterexample to the Akiyama–Seong Tetrapak Conjecture" (Zenodo,
  doi:10.5281/zenodo.25468198): the first counterexample, the tetrapak enlarged twice with one corner cut off.
  The solid here is the same enlarged tetrapak with three corners cut off.
* D. M. Y. Sommerville, Proc. Edinburgh Math. Soc. 41 (1923) 49–57: the tetrahedron No. 1.
* Prior art checked for a counterexample of five or fewer pieces (none found): arXiv, OpenAlex, Crossref,
  OpenCitations, Semantic Scholar, Zenodo and web searches, 24 December 2026; the list with verdicts is not part
  of this repository.

Licence: Apache-2.0 (see `LICENSE`).

Submission, when the author decides: <https://submit.palomar-registry.org/>.
