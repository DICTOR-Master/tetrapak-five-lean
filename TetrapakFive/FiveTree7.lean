module

public import TetrapakFive.FiveTree6

@[expose] public section

/-! Part 7 of 12 of the case tree of the five-tetrapak solid (the `grow` nodes with their checks, children first; in
the first part also the states). Written by
`scripts/gen_tree.py`. -/

namespace TetrapakFive

def tree73 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.twin 0) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) <|
  .nil

theorem tree73_ok : chk tree73 true st58 3 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree74 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.twin 0) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-1) (-1) 1) (V (1/4) (-3/4) (-7/4)) (4/5)) <|
  .nil

theorem tree74_ok : chk tree74 true st58 3 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree58 : Tree := .grow 1 1 3 6 (V 1 0 1) <|
  .cons 1 3 6 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) (-1) (-1)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 (-1) 1)
    (tree59) (.twin 1) <|
  .cons 1 5 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 (-1) 1) (mkMot 0 0 1 0 1 0 1 0 0 (-1) (-1) (-1))
    (.twin 1) (tree66) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree73) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree74) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree58_ok : chk tree58 true st43 2 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 1 1) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons (growOK_grow tree59_ok) growOK_twin <|
    deep_cons growOK_twin (growOK_grow tree66_ok) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree73_ok) <|
    deep_cons (growOK_grow tree74_ok) growOK_clash <|
    deep_nil

def tree78 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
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

theorem tree78_ok : chk tree78 true st77 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree79 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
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

theorem tree79_ok : chk tree79 true st77 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree77 : Tree := .grow 4 0 1 4 (V (-1) 1 0) <|
  .cons 0 1 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.twin 4) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 0 1 4 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.twin 4) <|
  .cons 3 2 1 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 (-1)) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) (tree78) <|
  .cons 5 4 1 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 (-1))
    (tree79) (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) <|
  .nil

theorem tree77_ok : chk tree77 true st76 4 (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash (growOK_grow tree78_ok) <|
    deep_cons (growOK_grow tree79_ok) growOK_clash <|
    deep_nil

def tree81 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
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

theorem tree81_ok : chk tree81 true st80 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree82 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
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

theorem tree82_ok : chk tree82 true st80 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree80 : Tree := .grow 4 0 1 2 (V (-1) (-1) 0) <|
  .cons 0 1 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.twin 4) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 0 1 4 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.twin 4) <|
  .cons 3 2 1 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 (-1)) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) (tree81) <|
  .cons 5 4 1 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 (-1))
    (tree82) (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) <|
  .nil

theorem tree80_ok : chk tree80 true st76 4 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash (growOK_grow tree81_ok) <|
    deep_cons (growOK_grow tree82_ok) growOK_clash <|
    deep_nil

def tree76 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (tree77) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (tree80) (.twin 0) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 3 true (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 3 true (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 3 true (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 true (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .nil

theorem tree76_ok : chk tree76 true st75 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) (-1) (-1)) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin (growOK_grow tree77_ok) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons (growOK_grow tree80_ok) growOK_twin <|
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

def tree85 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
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

theorem tree85_ok : chk tree85 true st84 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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
