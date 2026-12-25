module

public import Solution
/-! Axioms of every compared theorem. Expected for each: `[propext, Classical.choice, Quot.sound]`.
Run: `lake env lean checks/Axioms.lean`. -/

open TetrapakFive

#print axioms five_convexBody
#print axioms five_union
#print axioms pieces_tetrapak
#print axioms pieces_faceToFace
#print axioms five_complex
#print axioms five_not_tilesFaceToFace
#print axioms tetrapak_tilesFaceToFace
#print axioms two_tilesFaceToFace
#print axioms three_tilesFaceToFace
#print axioms fourA_tilesFaceToFace
#print axioms fourB_tilesFaceToFace
#print axioms two_complex
#print axioms three_complex
#print axioms fourA_complex
#print axioms fourB_complex
#print axioms five_tiles
#print axioms enum_le4
