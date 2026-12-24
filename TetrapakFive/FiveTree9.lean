module

public import TetrapakFive.FiveTree8

@[expose] public section

/-! Part 9 of 12 of the case tree of the five-tetrapak solid (the `grow` nodes with their checks, children first; in
the first part also the states). Written by
`scripts/gen_tree.py`. -/

namespace TetrapakFive

def tree94 : Tree := .grow 1 1 5 6 (V 1 0 1) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree95) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree96) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree94_ok : chk tree94 true st93 3 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) 2 0 0 0 = true :=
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
    deep_cons growOK_clash (growOK_grow tree95_ok) <|
    deep_cons (growOK_grow tree96_ok) growOK_clash <|
    deep_nil

def tree98 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree98_ok : chk tree98 true st97 4 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree99 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree99_ok : chk tree99 true st97 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree97 : Tree := .grow 1 1 5 6 (V 1 0 1) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree98) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree99) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree97_ok : chk tree97 true st93 3 (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1) 2 0 0 0 = true :=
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
    deep_cons growOK_clash (growOK_grow tree98_ok) <|
    deep_cons (growOK_grow tree99_ok) growOK_clash <|
    deep_nil

def tree93 : Tree := .grow 2 0 1 4 (V (-1) 1 0) <|
  .cons 0 1 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) (mkMot 0 1 0 1 0 0 0 0 1 0 0 0)
    (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) (.twin 2) <|
  .cons 0 1 4 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0)
    (.twin 2) (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 2 1 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) (mkMot 1 0 0 0 1 0 0 0 (-1) (-1) 1 1)
    (tree94) (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 4 1 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) (-1) 1 1) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1)
    (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) (tree97) <|
  .nil

theorem tree93_ok : chk tree93 true st92 2 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons (growOK_grow tree94_ok) growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree97_ok) <|
    deep_nil

def tree102 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree102_ok : chk tree102 true st101 4 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree103 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree103_ok : chk tree103 true st101 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree101 : Tree := .grow 1 1 5 6 (V 1 0 1) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree102) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree103) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree101_ok : chk tree101 true st100 3 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) 2 0 0 0 = true :=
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
    deep_cons growOK_clash (growOK_grow tree102_ok) <|
    deep_cons (growOK_grow tree103_ok) growOK_clash <|
    deep_nil

def tree105 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree105_ok : chk tree105 true st104 4 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree106 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree106_ok : chk tree106 true st104 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree104 : Tree := .grow 1 1 5 6 (V 1 0 1) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree105) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree106) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree104_ok : chk tree104 true st100 3 (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1) 2 0 0 0 = true :=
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
    deep_cons growOK_clash (growOK_grow tree105_ok) <|
    deep_cons (growOK_grow tree106_ok) growOK_clash <|
    deep_nil

def tree100 : Tree := .grow 2 0 1 2 (V (-1) (-1) 0) <|
  .cons 0 1 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) (mkMot 0 1 0 1 0 0 0 0 1 0 0 0)
    (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) (.twin 2) <|
  .cons 0 1 4 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0)
    (.twin 2) (.clash 1 false (V (-1) (-1) (-1)) (V 0 0 2) (2/3)) <|
  .cons 3 2 1 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) (-1) 1 1) (mkMot 1 0 0 0 1 0 0 0 (-1) (-1) 1 1)
    (tree101) (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 4 1 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) (-1) 1 1) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) (-1) 1 1)
    (.clash 0 true (V 1 1 (-1)) (V 0 0 2) (2/3)) (tree104) <|
  .nil

theorem tree100_ok : chk tree100 true st92 2 (mkMot 0 1 0 1 0 0 0 0 1 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons (growOK_grow tree101_ok) growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree104_ok) <|
    deep_nil

def tree110 : Tree := .grow 1 4 5 6 (V 1 1 0) <|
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

theorem tree110_ok : chk tree110 true st109 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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
