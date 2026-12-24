module

public import TetrapakFive.FiveTree4

@[expose] public section

/-! Part 5 of 12 of the case tree of the five-tetrapak solid (the `grow` nodes with their checks, children first; in
the first part also the states). Written by
`scripts/gen_tree.py`. -/

namespace TetrapakFive

def tree50 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) (.twin 0) <|
  .cons 0 4 5 (mkMot 1 0 0 0 0 1 0 (-1) 0 0 0 0) (mkMot 0 1 0 0 0 1 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 5 3 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 0 (-1) 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 0 5 4 (mkMot 0 1 0 0 0 (-1) (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 0 0 0)
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 1 3 5 (mkMot 1 0 0 0 1 0 0 0 1 0 0 (-2)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 1 5 3 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 2 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 2 0 6 (mkMot 0 1 0 1 0 0 0 0 (-1) 1 (-1) (-1)) (mkMot 0 0 1 1 0 0 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 2 6 0 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 3 0 1 (mkMot 0 1 0 0 0 1 1 0 0 1 (-1) (-1)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 3 0 6 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 1 (-1) (-1)) (mkMot 0 1 0 1 0 0 0 0 1 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 3 1 0 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 0 0 (-1) 1 0 0 1 1 (-1))
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 3 6 0 (mkMot 0 1 0 (-1) 0 0 0 0 1 1 1 (-1)) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 0 6 (mkMot 0 0 1 1 0 0 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 6 0 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 1 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 0 1 (mkMot (-1) 0 0 0 0 1 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 0 0 1 1 0 0 1 (-1) (-1))
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 5 0 6 (mkMot 0 (-1) 0 1 0 0 0 0 1 1 (-1) (-1)) (mkMot 0 0 (-1) 1 0 0 0 1 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 1 0 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 1 1 (-1)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 6 0 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 1 1 (-1)) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 6 2 3 (mkMot (-1) 0 0 0 0 1 0 1 0 2 0 0) (mkMot 0 (-1) 0 0 0 1 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) <|
  .nil

theorem tree50_ok : chk tree50 true st48 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

def tree48 : Tree := .grow 1 1 3 6 (V 1 0 1) <|
  .cons 1 3 6 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) (-1) (-1)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 (-1) 1)
    (.clash 3 true (V (-1) 1 (-1)) (V (-1) (-1) 1) (2/3)) (.twin 1) <|
  .cons 1 5 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 (-1) 1) (mkMot 0 0 1 0 1 0 1 0 0 (-1) (-1) (-1))
    (.twin 1) (.clash 3 true (V (-1) 1 (-1)) (V (-1) (-1) 1) (2/3)) <|
  .cons 2 0 5 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 0 0 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) <|
  .cons 2 6 5 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 (-2) 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 3 0 4 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 (-1) 0 0 0 1 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .cons 3 6 4 (mkMot 0 0 1 1 0 0 0 1 0 0 (-2) 0) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 4 0 3 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 0 0) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 0 0 0)
    (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 4 6 3 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 (-2) 0) (mkMot 0 1 0 1 0 0 0 0 1 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 0 2 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 0 0 0) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 6 2 (mkMot 0 1 0 1 0 0 0 0 (-1) 0 (-2) 0) (mkMot 0 0 1 1 0 0 0 (-1) 0 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 6 3 1 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 1 (-1) 1) (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree49) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree50) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree48_ok : chk tree48 true st44 3 (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1) 2 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree49_ok) <|
    deep_cons (growOK_grow tree50_ok) growOK_clash <|
    deep_nil

def tree44 : Tree := .grow 2 0 1 4 (V (-1) 1 0) <|
  .cons 0 1 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) (mkMot 0 1 0 1 0 0 0 0 1 0 0 0)
    (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) (.twin 2) <|
  .cons 0 1 4 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0)
    (.twin 2) (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 2 1 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) (mkMot 1 0 0 0 1 0 0 0 (-1) (-1) 1 1)
    (tree45) (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 4 1 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) (-1) 1 1) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1)
    (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) (tree48) <|
  .nil

theorem tree44_ok : chk tree44 true st43 2 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons (growOK_grow tree45_ok) growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree48_ok) <|
    deep_nil

def tree53 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) (.twin 0) <|
  .cons 0 4 5 (mkMot 1 0 0 0 0 1 0 (-1) 0 0 0 0) (mkMot 0 1 0 0 0 1 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 5 3 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 0 (-1) 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 0 5 4 (mkMot 0 1 0 0 0 (-1) (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 0 0 0)
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 1 3 5 (mkMot 1 0 0 0 1 0 0 0 1 0 0 (-2)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 1 5 3 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 2 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 2 0 6 (mkMot 0 1 0 1 0 0 0 0 (-1) 1 (-1) (-1)) (mkMot 0 0 1 1 0 0 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 2 6 0 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 3 0 1 (mkMot 0 1 0 0 0 1 1 0 0 1 (-1) (-1)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 3 0 6 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 1 (-1) (-1)) (mkMot 0 1 0 1 0 0 0 0 1 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 3 1 0 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 0 0 (-1) 1 0 0 1 1 (-1))
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 3 6 0 (mkMot 0 1 0 (-1) 0 0 0 0 1 1 1 (-1)) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 0 6 (mkMot 0 0 1 1 0 0 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 6 0 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 1 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 0 1 (mkMot (-1) 0 0 0 0 1 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 0 0 1 1 0 0 1 (-1) (-1))
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 5 0 6 (mkMot 0 (-1) 0 1 0 0 0 0 1 1 (-1) (-1)) (mkMot 0 0 (-1) 1 0 0 0 1 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 1 0 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 1 1 (-1)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 6 0 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 1 1 (-1)) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 6 2 3 (mkMot (-1) 0 0 0 0 1 0 1 0 2 0 0) (mkMot 0 (-1) 0 0 0 1 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) <|
  .nil

theorem tree53_ok : chk tree53 true st52 4 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

def tree54 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) (.twin 0) <|
  .cons 0 4 5 (mkMot 1 0 0 0 0 1 0 (-1) 0 0 0 0) (mkMot 0 1 0 0 0 1 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 5 3 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 0 (-1) 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 0 5 4 (mkMot 0 1 0 0 0 (-1) (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 0 0 0)
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 1 3 5 (mkMot 1 0 0 0 1 0 0 0 1 0 0 (-2)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 1 5 3 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 2 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 2 0 6 (mkMot 0 1 0 1 0 0 0 0 (-1) 1 (-1) (-1)) (mkMot 0 0 1 1 0 0 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 2 6 0 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 3 0 1 (mkMot 0 1 0 0 0 1 1 0 0 1 (-1) (-1)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 3 0 6 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 1 (-1) (-1)) (mkMot 0 1 0 1 0 0 0 0 1 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 3 1 0 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 0 0 (-1) 1 0 0 1 1 (-1))
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 3 6 0 (mkMot 0 1 0 (-1) 0 0 0 0 1 1 1 (-1)) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 0 6 (mkMot 0 0 1 1 0 0 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 6 0 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 1 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 0 1 (mkMot (-1) 0 0 0 0 1 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 0 0 1 1 0 0 1 (-1) (-1))
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 5 0 6 (mkMot 0 (-1) 0 1 0 0 0 0 1 1 (-1) (-1)) (mkMot 0 0 (-1) 1 0 0 0 1 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 1 0 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 1 1 (-1)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 6 0 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 1 1 (-1)) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 6 2 3 (mkMot (-1) 0 0 0 0 1 0 1 0 2 0 0) (mkMot 0 (-1) 0 0 0 1 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) <|
  .nil

theorem tree54_ok : chk tree54 true st52 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

def tree52 : Tree := .grow 1 1 3 6 (V 1 0 1) <|
  .cons 1 3 6 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) (-1) (-1)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 (-1) 1)
    (.clash 3 true (V (-1) 1 (-1)) (V (-1) (-1) 1) (2/3)) (.twin 1) <|
  .cons 1 5 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 (-1) 1) (mkMot 0 0 1 0 1 0 1 0 0 (-1) (-1) (-1))
    (.twin 1) (.clash 3 true (V (-1) 1 (-1)) (V (-1) (-1) 1) (2/3)) <|
  .cons 2 0 5 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 0 0 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) <|
  .cons 2 6 5 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 (-2) 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 3 0 4 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 (-1) 0 0 0 1 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .cons 3 6 4 (mkMot 0 0 1 1 0 0 0 1 0 0 (-2) 0) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 4 0 3 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 0 0) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 0 0 0)
    (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 4 6 3 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 (-2) 0) (mkMot 0 1 0 1 0 0 0 0 1 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 0 2 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 0 0 0) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 6 2 (mkMot 0 1 0 1 0 0 0 0 (-1) 0 (-2) 0) (mkMot 0 0 1 1 0 0 0 (-1) 0 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 6 3 1 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 1 (-1) 1) (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree53) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree54) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree52_ok : chk tree52 true st51 3 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) 2 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree53_ok) <|
    deep_cons (growOK_grow tree54_ok) growOK_clash <|
    deep_nil

def tree56 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) (.twin 0) <|
  .cons 0 4 5 (mkMot 1 0 0 0 0 1 0 (-1) 0 0 0 0) (mkMot 0 1 0 0 0 1 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 5 3 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 0 (-1) 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 0 5 4 (mkMot 0 1 0 0 0 (-1) (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 0 0 0)
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 1 3 5 (mkMot 1 0 0 0 1 0 0 0 1 0 0 (-2)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 1 5 3 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 2 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 2 0 6 (mkMot 0 1 0 1 0 0 0 0 (-1) 1 (-1) (-1)) (mkMot 0 0 1 1 0 0 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 2 6 0 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 3 0 1 (mkMot 0 1 0 0 0 1 1 0 0 1 (-1) (-1)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 3 0 6 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 1 (-1) (-1)) (mkMot 0 1 0 1 0 0 0 0 1 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 3 1 0 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 0 0 (-1) 1 0 0 1 1 (-1))
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 3 6 0 (mkMot 0 1 0 (-1) 0 0 0 0 1 1 1 (-1)) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 0 6 (mkMot 0 0 1 1 0 0 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 6 0 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 1 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 0 1 (mkMot (-1) 0 0 0 0 1 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 0 0 1 1 0 0 1 (-1) (-1))
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 5 0 6 (mkMot 0 (-1) 0 1 0 0 0 0 1 1 (-1) (-1)) (mkMot 0 0 (-1) 1 0 0 0 1 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 1 0 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 1 1 (-1)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 6 0 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 1 1 (-1)) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 6 2 3 (mkMot (-1) 0 0 0 0 1 0 1 0 2 0 0) (mkMot 0 (-1) 0 0 0 1 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) <|
  .nil

theorem tree56_ok : chk tree56 true st55 4 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

def tree57 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 2 false (V (-2) 0 0) (V 1 1 (-1)) (2/3)) (.twin 0) <|
  .cons 0 4 5 (mkMot 1 0 0 0 0 1 0 (-1) 0 0 0 0) (mkMot 0 1 0 0 0 1 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 5 3 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 0 (-1) 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 0 5 4 (mkMot 0 1 0 0 0 (-1) (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 0 0 0)
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 1 3 5 (mkMot 1 0 0 0 1 0 0 0 1 0 0 (-2)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 1 5 3 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 2 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 2 0 6 (mkMot 0 1 0 1 0 0 0 0 (-1) 1 (-1) (-1)) (mkMot 0 0 1 1 0 0 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 2 6 0 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 3 0 1 (mkMot 0 1 0 0 0 1 1 0 0 1 (-1) (-1)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 3 0 6 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 1 (-1) (-1)) (mkMot 0 1 0 1 0 0 0 0 1 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 3 1 0 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 1 1 (-1)) (mkMot 0 1 0 0 0 (-1) 1 0 0 1 1 (-1))
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 3 6 0 (mkMot 0 1 0 (-1) 0 0 0 0 1 1 1 (-1)) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 0 6 (mkMot 0 0 1 1 0 0 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 4 6 0 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 1 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 0 1 (mkMot (-1) 0 0 0 0 1 0 1 0 1 (-1) (-1)) (mkMot 0 (-1) 0 0 0 1 1 0 0 1 (-1) (-1))
    (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) <|
  .cons 5 0 6 (mkMot 0 (-1) 0 1 0 0 0 0 1 1 (-1) (-1)) (mkMot 0 0 (-1) 1 0 0 0 1 0 1 (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-1/4) (-3/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) <|
  .cons 5 1 0 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 1 1 (-1)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 6 0 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 1 1 (-1)) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 1 1 (-1))
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) (1/4) (-3/4)) (4/5)) <|
  .cons 6 2 3 (mkMot (-1) 0 0 0 0 1 0 1 0 2 0 0) (mkMot 0 (-1) 0 0 0 1 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) <|
  .nil

theorem tree57_ok : chk tree57 true st55 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

def tree55 : Tree := .grow 1 1 3 6 (V 1 0 1) <|
  .cons 1 3 6 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) (-1) (-1)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 (-1) 1)
    (.clash 3 true (V (-1) 1 (-1)) (V (-1) (-1) 1) (2/3)) (.twin 1) <|
  .cons 1 5 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 (-1) 1) (mkMot 0 0 1 0 1 0 1 0 0 (-1) (-1) (-1))
    (.twin 1) (.clash 3 true (V (-1) 1 (-1)) (V (-1) (-1) 1) (2/3)) <|
  .cons 2 0 5 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 0 0 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) <|
  .cons 2 6 5 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 (-2) 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 3 0 4 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 (-1) 0 0 0 1 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .cons 3 6 4 (mkMot 0 0 1 1 0 0 0 1 0 0 (-2) 0) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 4 0 3 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 0 0) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 0 0 0)
    (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 4 6 3 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 (-2) 0) (mkMot 0 1 0 1 0 0 0 0 1 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 0 2 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 0 0 0) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 5 6 2 (mkMot 0 1 0 1 0 0 0 0 (-1) 0 (-2) 0) (mkMot 0 0 1 1 0 0 0 (-1) 0 0 (-2) 0)
    (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 (-1) (-1)) (2/3)) <|
  .cons 6 3 1 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 1 (-1) 1) (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree56) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree57) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree55_ok : chk tree55 true st51 3 (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1) 2 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree56_ok) <|
    deep_cons (growOK_grow tree57_ok) growOK_clash <|
    deep_nil

def tree51 : Tree := .grow 2 0 1 2 (V (-1) (-1) 0) <|
  .cons 0 1 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) (mkMot 0 1 0 1 0 0 0 0 1 0 0 0)
    (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) (.twin 2) <|
  .cons 0 1 4 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0)
    (.twin 2) (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 2 1 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) (mkMot 1 0 0 0 1 0 0 0 (-1) (-1) 1 1)
    (tree52) (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 4 1 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) (-1) 1 1) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1)
    (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) (tree55) <|
  .nil

theorem tree51_ok : chk tree51 true st43 2 (mkMot 0 1 0 1 0 0 0 0 1 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons (growOK_grow tree52_ok) growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree55_ok) <|
    deep_nil

def tree61 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
  .cons 0 1 3 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 0 0 2) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 0 0 2)
    (.clash 1 false (V (-1) (-1) 3) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 0 1 5 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 0 0 2) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 1 false (V (-1) (-1) 3) (V 0 0 0) (2/3)) <|
  .cons 0 6 2 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 2) (mkMot 0 1 0 0 0 1 (-1) 0 0 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 0 6 3 (mkMot 0 1 0 0 0 (-1) (-1) 0 0 0 0 2) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 0 6 4 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 2) (mkMot 0 0 1 0 (-1) 0 (-1) 0 0 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 0 6 5 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 2) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 1 0 3 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 0 0) (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0)
    (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 1 0 5 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 0 0)
    (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) <|
  .cons 2 3 0 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) (-1) (-1) 1) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 2 3 6 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 (-1) 1)
    (.clash 2 false (V (-1) 1 (-1)) (V 0 0 2) (2/3)) (.twin 1) <|
  .cons 2 4 0 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 (-1) (-1) 1) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 (-1) (-1) 1)
    (.clash 3 false (V (-3) (-1) 1) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 2 4 6 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 1 (-1) 1) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 (-1) 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 5 false (V (-3) 1 1) (V 0 0 0) (2/3)) <|
  .cons 3 2 0 (mkMot 0 (-1) 0 1 0 0 0 0 1 (-1) (-1) 1) (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) 1)
    (.clash 1 false (V (-1) (-1) 3) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 2 6 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 1 (-1) 1) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 (-1) 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 2 false (V (-1) 1 3) (V 0 0 0) (2/3)) <|
  .cons 3 5 0 (mkMot 1 0 0 0 0 1 0 (-1) 0 (-1) (-1) 1) (mkMot 0 0 1 1 0 0 0 (-1) 0 (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 5 1 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 1 (-1) 1) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 (-1) 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (1/4) (5/4)) (4/5)) (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 5 6 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 1) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 1 (-1) 1)
    (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 4 2 0 (mkMot 1 0 0 0 0 (-1) 0 1 0 (-1) (-1) 1) (mkMot 0 0 (-1) 1 0 0 0 1 0 (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 3 false (V (-3) (-1) 1) (V 0 0 0) (2/3)) <|
  .cons 4 2 6 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 (-1) 1 1) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 1 (-1) 1)
    (.clash 5 false (V (-3) 1 1) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 4 5 0 (mkMot 0 1 0 1 0 0 0 0 (-1) (-1) (-1) 1) (mkMot 1 0 0 0 1 0 0 0 (-1) (-1) (-1) 1)
    (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 4 5 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 (-1) 1) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1)
    (.twin 1) (.clash 2 false (V (-1) 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 3 0 (mkMot 0 0 1 1 0 0 0 1 0 (-1) (-1) 1) (mkMot 1 0 0 0 0 1 0 1 0 (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 3 1 (mkMot 1 0 0 0 0 (-1) 0 1 0 (-1) 1 1) (mkMot 0 0 (-1) 1 0 0 0 1 0 1 (-1) 1)
    (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (1/4) (5/4)) (4/5)) <|
  .cons 5 3 6 (mkMot (-1) 0 0 0 0 1 0 1 0 1 (-1) 1) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 4 0 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) 1) (mkMot 0 1 0 1 0 0 0 0 1 (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 1 false (V (-1) (-1) 3) (V 0 0 0) (2/3)) <|
  .cons 5 4 6 (mkMot 0 1 0 (-1) 0 0 0 0 1 (-1) 1 1) (mkMot (-1) 0 0 0 1 0 0 0 1 1 (-1) 1)
    (.clash 2 false (V (-1) 1 3) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 6 0 2 (mkMot 0 1 0 0 0 1 1 0 0 0 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 0)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (1/4) (5/4)) (4/5)) <|
  .cons 6 0 3 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 0)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 6 0 4 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 0) (mkMot 0 (-1) 0 0 0 1 1 0 0 0 0 0)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (1/4) (5/4)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 6 0 5 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 0)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .nil

theorem tree61_ok : chk tree61 true st60 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

def tree62 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
  .cons 0 1 3 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 0 0 2) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 0 0 2)
    (.clash 1 false (V (-1) (-1) 3) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 0 1 5 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 0 0 2) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 1 false (V (-1) (-1) 3) (V 0 0 0) (2/3)) <|
  .cons 0 6 2 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 2) (mkMot 0 1 0 0 0 1 (-1) 0 0 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 0 6 3 (mkMot 0 1 0 0 0 (-1) (-1) 0 0 0 0 2) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 0 6 4 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 2) (mkMot 0 0 1 0 (-1) 0 (-1) 0 0 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 0 6 5 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 2) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 2)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 1 0 3 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 0 0) (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0)
    (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 1 0 5 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 0 0)
    (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) (.clash 1 true (V 0 (-2) 2) (V (1/4) (-1/4) (-1/4)) (2/3)) <|
  .cons 2 3 0 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) (-1) (-1) 1) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 2 3 6 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 (-1) 1)
    (.clash 2 false (V (-1) 1 (-1)) (V 0 0 2) (2/3)) (.twin 1) <|
  .cons 2 4 0 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 (-1) (-1) 1) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 (-1) (-1) 1)
    (.clash 3 false (V (-3) (-1) 1) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 2 4 6 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 1 (-1) 1) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 (-1) 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 5 false (V (-3) 1 1) (V 0 0 0) (2/3)) <|
  .cons 3 2 0 (mkMot 0 (-1) 0 1 0 0 0 0 1 (-1) (-1) 1) (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) 1)
    (.clash 1 false (V (-1) (-1) 3) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 2 6 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 1 (-1) 1) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 (-1) 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 2 false (V (-1) 1 3) (V 0 0 0) (2/3)) <|
  .cons 3 5 0 (mkMot 1 0 0 0 0 1 0 (-1) 0 (-1) (-1) 1) (mkMot 0 0 1 1 0 0 0 (-1) 0 (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 5 1 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 1 (-1) 1) (mkMot 1 0 0 0 0 (-1) 0 (-1) 0 (-1) 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (1/4) (5/4)) (4/5)) (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 5 6 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 1) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 1 (-1) 1)
    (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 4 2 0 (mkMot 1 0 0 0 0 (-1) 0 1 0 (-1) (-1) 1) (mkMot 0 0 (-1) 1 0 0 0 1 0 (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 3 false (V (-3) (-1) 1) (V 0 0 0) (2/3)) <|
  .cons 4 2 6 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 (-1) 1 1) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 1 (-1) 1)
    (.clash 5 false (V (-3) 1 1) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 4 5 0 (mkMot 0 1 0 1 0 0 0 0 (-1) (-1) (-1) 1) (mkMot 1 0 0 0 1 0 0 0 (-1) (-1) (-1) 1)
    (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 4 5 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 (-1) 1) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1)
    (.twin 1) (.clash 2 false (V (-1) 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 3 0 (mkMot 0 0 1 1 0 0 0 1 0 (-1) (-1) 1) (mkMot 1 0 0 0 0 1 0 1 0 (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 3 1 (mkMot 1 0 0 0 0 (-1) 0 1 0 (-1) 1 1) (mkMot 0 0 (-1) 1 0 0 0 1 0 1 (-1) 1)
    (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (1/4) (5/4)) (4/5)) <|
  .cons 5 3 6 (mkMot (-1) 0 0 0 0 1 0 1 0 1 (-1) 1) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 4 0 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) 1) (mkMot 0 1 0 1 0 0 0 0 1 (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 1 false (V (-1) (-1) 3) (V 0 0 0) (2/3)) <|
  .cons 5 4 6 (mkMot 0 1 0 (-1) 0 0 0 0 1 (-1) 1 1) (mkMot (-1) 0 0 0 1 0 0 0 1 1 (-1) 1)
    (.clash 2 false (V (-1) 1 3) (V 0 0 0) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 6 0 2 (mkMot 0 1 0 0 0 1 1 0 0 0 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 0)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (1/4) (5/4)) (4/5)) <|
  .cons 6 0 3 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 0)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 6 0 4 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 0) (mkMot 0 (-1) 0 0 0 1 1 0 0 0 0 0)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (1/4) (5/4)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .cons 6 0 5 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 0)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) (.clash 0 true (V 1 (-1) (-1)) (V (3/8) (1/4) (3/2)) (4/5)) <|
  .nil

theorem tree62_ok : chk tree62 true st60 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

end TetrapakFive
