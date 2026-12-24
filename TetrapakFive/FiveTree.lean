module

public import TetrapakFive.FiveTree12

@[expose] public section

/-!
# The case tree of the five-tetrapak solid

Written by `scripts/gen_tree.py` (141 `grow` nodes, 5884 leaves, in the modules `FiveTree1` to `FiveTree12`). The
tree starts from the solid itself and looks only at facets through its corner `(0, 0, 0)`. Every `grow` node
`treeN` has its own theorem `treeN_ok` (its Boolean part decided in the kernel; `stN` is the state after it).
-/

namespace TetrapakFive

/-- the case tree -/
def fiveTree : Tree := tree0

theorem fiveTree_ok : chk fiveTree true (fun _ => idMot) 0 idMot 0 0 0 0 = true := tree0_ok

/-- **the five-tetrapak solid has no face-to-face tiling** -/
theorem five_not_tiles : ¬ TilesFaceToFace five := not_tiles_of_chk fiveTree_ok

end TetrapakFive
