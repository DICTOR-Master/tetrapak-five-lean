module

public import TetrapakFive.FiveTree2

@[expose] public section

/-! Part 3 of 12 of the case tree of the five-tetrapak solid (the `grow` nodes with their checks, children first; in
the first part also the states). Written by
`scripts/gen_tree.py`. -/

namespace TetrapakFive

def tree25 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.twin 0) <|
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
    (.clash 3 false (V (-2) 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 false (V (-2) 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) <|
  .nil

theorem tree25_ok : chk tree25 true st23 3 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) 1 0 0 0 = true :=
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

def tree23 : Tree := .grow 1 0 1 2 (V (-1) (-1) 0) <|
  .cons 0 1 2 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 0 0) (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0)
    (.twin 1) (tree24) <|
  .cons 0 1 4 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 0 0)
    (tree25) (.twin 1) <|
  .cons 3 2 1 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) (-1) (-1) 1) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 2 true (V (-1) 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 4 1 (mkMot 0 1 0 1 0 0 0 0 (-1) (-1) (-1) 1) (mkMot 1 0 0 0 1 0 0 0 (-1) (-1) (-1) 1)
    (.clash 2 true (V (-1) 1 (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .nil

theorem tree23_ok : chk tree23 true st22 2 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin (growOK_grow tree24_ok) <|
    deep_cons (growOK_grow tree25_ok) growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

def tree27 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.twin 0) <|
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
    (.clash 3 false (V (-2) 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 false (V (-2) 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) <|
  .nil

theorem tree27_ok : chk tree27 true st26 3 (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0) 1 0 0 0 = true :=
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

def tree28 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.twin 0) <|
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
    (.clash 3 false (V (-2) 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 3 false (V (-2) 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 2 false (V 0 2 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) <|
  .nil

theorem tree28_ok : chk tree28 true st26 3 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) 1 0 0 0 = true :=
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

def tree26 : Tree := .grow 1 0 1 2 (V (-1) (-1) 0) <|
  .cons 0 1 2 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 0 0) (mkMot (-1) 0 0 0 1 0 0 0 1 0 0 0)
    (.twin 1) (tree27) <|
  .cons 0 1 4 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 0 0 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 0 0)
    (tree28) (.twin 1) <|
  .cons 3 2 1 (mkMot 1 0 0 0 (-1) 0 0 0 (-1) (-1) (-1) 1) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) (-1) (-1) 1)
    (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) (.clash 2 true (V (-1) 1 (-1)) (V 0 0 2) (2/3)) <|
  .cons 5 4 1 (mkMot 0 1 0 1 0 0 0 0 (-1) (-1) (-1) 1) (mkMot 1 0 0 0 1 0 0 0 (-1) (-1) (-1) 1)
    (.clash 2 true (V (-1) 1 (-1)) (V 0 0 2) (2/3)) (.clash 0 true (V 1 (-1) (-1)) (V 0 0 2) (2/3)) <|
  .nil

theorem tree26_ok : chk tree26 true st22 2 (mkMot 0 1 0 1 0 0 0 0 1 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin (growOK_grow tree27_ok) <|
    deep_cons (growOK_grow tree28_ok) growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_nil

def tree31 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.twin 0) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) 1 1) (V (1/4) (3/4) (-7/4)) (4/5)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) 1 1) (V (1/4) (3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) 1 1) (V (1/4) (3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 4 true (V (-1) 1 1) (V (1/4) (3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) <|
  .nil

theorem tree31_ok : chk tree31 true st30 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) 1 (-1)) 2 0 0 0 = true :=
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

def tree32 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.twin 0) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) 1 1) (V (1/4) (3/4) (-7/4)) (4/5)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) 1 1) (V (1/4) (3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) 1 1) (V (1/4) (3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 4 true (V (-1) 1 1) (V (1/4) (3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) <|
  .nil

theorem tree32_ok : chk tree32 true st30 4 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) 1 (-1)) 2 0 0 0 = true :=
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

def tree30 : Tree := .grow 2 1 3 6 (V 1 0 1) <|
  .cons 1 3 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 1 1) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.twin 2) (.clash 3 true (V (-1) (-1) (-1)) (V (-1) 1 1) (2/3)) <|
  .cons 1 5 6 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 1 1)
    (.clash 3 true (V (-1) (-1) (-1)) (V (-1) 1 1) (2/3)) (.twin 2) <|
  .cons 2 0 5 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.clash 2 true (V 0 2 2) (V (1/4) (1/4) (-1/4)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 2 6 5 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 0 2 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 2 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 3 0 4 (mkMot 0 0 1 1 0 0 0 1 0 0 0 0) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) (5/8) (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 3 6 4 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 0 2 0) (mkMot 0 0 1 (-1) 0 0 0 1 0 0 2 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 4 0 3 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 1 0 1 0 0 0 0 1 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 2 true (V 0 2 2) (V (1/4) (1/4) (-1/4)) (2/3)) <|
  .cons 4 6 3 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 2 0) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 0 2 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 5 0 2 (mkMot 0 1 0 1 0 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 1 0 0 0 (-1) 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (5/8) (-1/2)) (4/5)) <|
  .cons 5 6 2 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 0 2 0) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 0 2 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 6 3 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) 1 (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 1 1)
    (tree31) (.clash 0 true (V 0 0 2) (V (5/4) (5/8) (-1/2)) (4/5)) <|
  .cons 6 5 1 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 1 1 1) (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (5/8) (-1/2)) (4/5)) (tree32) <|
  .nil

theorem tree30_ok : chk tree30 true st29 3 (mkMot 0 (-1) 0 1 0 0 0 0 (-1) (-1) (-1) 1) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons (growOK_grow tree31_ok) growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree32_ok) <|
    deep_nil

def tree34 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.twin 0) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) 1 1) (V (1/4) (3/4) (-7/4)) (4/5)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) 1 1) (V (1/4) (3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) 1 1) (V (1/4) (3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 4 true (V (-1) 1 1) (V (1/4) (3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) <|
  .nil

theorem tree34_ok : chk tree34 true st33 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) 1 (-1)) 2 0 0 0 = true :=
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

def tree35 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (.clash 1 false (V (-2) 0 0) (V 1 (-1) (-1)) (2/3)) (.twin 0) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) 1 1) (V (1/4) (3/4) (-7/4)) (4/5)) <|
  .cons 6 2 4 (mkMot 0 0 (-1) 0 1 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 1 0 0 0 1 2 0 0)
    (.clash 4 true (V (-1) 1 1) (V (1/4) (3/8) (-3/2)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 2 (mkMot 0 (-1) 0 0 0 (-1) 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 (-1) 0 1 0 2 0 0)
    (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 3 5 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 2 0 0) (mkMot 0 0 1 0 1 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) <|
  .cons 6 4 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 1 2 0 0) (mkMot 0 0 (-1) 0 (-1) 0 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 4 true (V (-1) 1 1) (V (1/4) (3/8) (-3/2)) (4/5)) <|
  .cons 6 4 5 (mkMot 0 1 0 0 0 1 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 0 1 0 (-1) 0 2 0 0)
    (.clash 4 true (V (-1) 1 1) (V (1/4) (3/4) (-7/4)) (4/5)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 0 0 (-2)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 2 0 0)
    (.clash 0 false (V 2 0 (-2)) (V 0 0 0) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 6 5 4 (mkMot (-1) 0 0 0 0 (-1) 0 (-1) 0 2 0 0) (mkMot 0 1 0 0 0 (-1) 1 0 0 0 0 (-2))
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 1 false (V 0 (-2) (-2)) (V 0 0 0) (2/3)) <|
  .nil

theorem tree35_ok : chk tree35 true st33 4 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) 1 (-1)) 2 0 0 0 = true :=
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

def tree33 : Tree := .grow 2 1 3 6 (V 1 0 1) <|
  .cons 1 3 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 1 1) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.twin 2) (.clash 3 true (V (-1) (-1) (-1)) (V (-1) 1 1) (2/3)) <|
  .cons 1 5 6 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 1 1)
    (.clash 3 true (V (-1) (-1) (-1)) (V (-1) 1 1) (2/3)) (.twin 2) <|
  .cons 2 0 5 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.clash 2 true (V 0 2 2) (V (1/4) (1/4) (-1/4)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 2 6 5 (mkMot 0 0 (-1) (-1) 0 0 0 1 0 0 2 0) (mkMot 0 (-1) 0 (-1) 0 0 0 0 1 0 2 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 3 0 4 (mkMot 0 0 1 1 0 0 0 1 0 0 0 0) (mkMot 0 (-1) 0 1 0 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) (5/8) (-1/2)) (4/5)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 3 6 4 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 0 2 0) (mkMot 0 0 1 (-1) 0 0 0 1 0 0 2 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 4 0 3 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 1 0 1 0 0 0 0 1 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 2 true (V 0 2 2) (V (1/4) (1/4) (-1/4)) (2/3)) <|
  .cons 4 6 3 (mkMot 0 1 0 (-1) 0 0 0 0 1 0 2 0) (mkMot 0 0 (-1) (-1) 0 0 0 (-1) 0 0 2 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 5 0 2 (mkMot 0 1 0 1 0 0 0 0 (-1) 0 0 0) (mkMot 0 0 1 1 0 0 0 (-1) 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) (5/8) (-1/2)) (4/5)) <|
  .cons 5 6 2 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 0 2 0) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 0 2 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 6 3 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) 1 (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 1 1)
    (tree34) (.clash 0 true (V 0 0 2) (V (5/4) (5/8) (-1/2)) (4/5)) <|
  .cons 6 5 1 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 1 1 1) (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) 1 (-1))
    (.clash 0 true (V 0 0 2) (V (5/4) (5/8) (-1/2)) (4/5)) (tree35) <|
  .nil

theorem tree33_ok : chk tree33 true st29 3 (mkMot 0 1 0 1 0 0 0 0 (-1) (-1) (-1) 1) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons (growOK_grow tree34_ok) growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree35_ok) <|
    deep_nil

end TetrapakFive
