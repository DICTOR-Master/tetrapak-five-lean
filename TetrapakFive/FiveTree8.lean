module

public import TetrapakFive.FiveTree7

@[expose] public section

/-! Part 8 of 12 of the case tree of the five-tetrapak solid (the `grow` nodes with their checks, children first; in
the first part also the states). Written by
`scripts/gen_tree.py`. -/

namespace TetrapakFive

def tree86 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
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

theorem tree86_ok : chk tree86 true st84 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree84 : Tree := .grow 4 0 1 4 (V (-1) 1 0) <|
  .cons 0 1 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.twin 4) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 0 1 4 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.twin 4) <|
  .cons 3 2 1 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 (-1)) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) (tree85) <|
  .cons 5 4 1 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 (-1))
    (tree86) (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) <|
  .nil

theorem tree84_ok : chk tree84 true st83 4 (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash (growOK_grow tree85_ok) <|
    deep_cons (growOK_grow tree86_ok) growOK_clash <|
    deep_nil

def tree88 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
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

theorem tree88_ok : chk tree88 true st87 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree89 : Tree := .grow 1 2 3 6 (V 1 (-1) 0) <|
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

theorem tree89_ok : chk tree89 true st87 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree87 : Tree := .grow 4 0 1 2 (V (-1) (-1) 0) <|
  .cons 0 1 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.twin 4) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 0 1 4 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.twin 4) <|
  .cons 3 2 1 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 (-1)) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) (tree88) <|
  .cons 5 4 1 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 (-1))
    (tree89) (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) <|
  .nil

theorem tree87_ok : chk tree87 true st83 4 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash (growOK_grow tree88_ok) <|
    deep_cons (growOK_grow tree89_ok) growOK_clash <|
    deep_nil

def tree83 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (tree84) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (tree87) (.twin 0) <|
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

theorem tree83_ok : chk tree83 true st75 3 (mkMot 0 0 1 0 1 0 1 0 0 (-1) (-1) (-1)) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin (growOK_grow tree84_ok) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons (growOK_grow tree87_ok) growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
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

def tree90 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree90_ok : chk tree90 true st75 3 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree91 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree91_ok : chk tree91 true st75 3 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree75 : Tree := .grow 1 1 3 6 (V 1 0 1) <|
  .cons 1 3 6 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) (-1) (-1)) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 (-1) 1)
    (tree76) (.twin 1) <|
  .cons 1 5 6 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 (-1) 1) (mkMot 0 0 1 0 1 0 1 0 0 (-1) (-1) (-1))
    (.twin 1) (tree83) <|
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
    (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) (tree90) <|
  .cons 6 5 1 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 1 (-1) 1)
    (tree91) (.clash 0 true (V 0 0 2) (V (5/4) (-5/8) (-1/2)) (4/5)) <|
  .nil

theorem tree75_ok : chk tree75 true st43 2 (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 1 1) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons (growOK_grow tree76_ok) growOK_twin <|
    deep_cons growOK_twin (growOK_grow tree83_ok) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree90_ok) <|
    deep_cons (growOK_grow tree91_ok) growOK_clash <|
    deep_nil

def tree43 : Tree := .grow 0 0 1 4 (V (-1) 1 0) <|
  .cons 0 1 2 (mkMot 0 (-1) 0 1 0 0 0 0 1 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (tree44) (.twin 0) <|
  .cons 0 1 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 1 0 1 0 0 0 0 1 0 0 0)
    (.twin 0) (tree51) <|
  .cons 3 2 1 (mkMot (-1) 0 0 0 1 0 0 0 (-1) 1 1 1) (mkMot 0 1 0 (-1) 0 0 0 0 (-1) 1 1 1)
    (tree58) (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (3/4) (5/4)) (2/3)) <|
  .cons 5 4 1 (mkMot 0 (-1) 0 (-1) 0 0 0 0 (-1) 1 1 1) (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 1 1)
    (.clash 0 true (V 1 (-1) (-1)) (V (3/4) (3/4) (5/4)) (2/3)) (tree75) <|
  .nil

theorem tree43_ok : chk tree43 true st0 1 (mkMot (-1) 0 0 0 (-1) 0 0 0 (-1) 1 (-1) 1) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons (growOK_grow tree44_ok) growOK_twin <|
    deep_cons growOK_twin (growOK_grow tree51_ok) <|
    deep_cons (growOK_grow tree58_ok) growOK_clash <|
    deep_cons growOK_clash (growOK_grow tree75_ok) <|
    deep_nil

def tree95 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree95_ok : chk tree95 true st94 4 (mkMot 1 0 0 0 (-1) 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

def tree96 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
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

theorem tree96_ok : chk tree96 true st94 4 (mkMot 1 0 0 0 1 0 0 0 1 (-1) (-1) (-1)) 1 0 0 0 = true :=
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

end TetrapakFive
