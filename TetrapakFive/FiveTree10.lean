module

public import TetrapakFive.FiveTree9

@[expose] public section

/-! Part 10 of 12 of the case tree of the five-tetrapak solid (the `grow` nodes with their checks, children first; in
the first part also the states). Written by
`scripts/gen_tree.py`. -/

namespace TetrapakFive

def tree111 : Tree := .grow 1 4 5 6 (V 1 1 0) <|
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

theorem tree111_ok : chk tree111 true st109 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree109 : Tree := .grow 4 0 1 4 (V (-1) 1 0) <|
  .cons 0 1 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.twin 4) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 0 1 4 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.twin 4) <|
  .cons 3 2 1 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 (-1)) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) (tree110) <|
  .cons 5 4 1 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 (-1))
    (tree111) (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) <|
  .nil

theorem tree109_ok : chk tree109 true st108 4 (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash (growOK_grow tree110_ok) <|
    deep_cons (growOK_grow tree111_ok) growOK_clash <|
    deep_nil

def tree113 : Tree := .grow 1 4 5 6 (V 1 1 0) <|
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

theorem tree113_ok : chk tree113 true st112 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree114 : Tree := .grow 1 4 5 6 (V 1 1 0) <|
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

theorem tree114_ok : chk tree114 true st112 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree112 : Tree := .grow 4 0 1 2 (V (-1) (-1) 0) <|
  .cons 0 1 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.twin 4) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 0 1 4 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.twin 4) <|
  .cons 3 2 1 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 (-1)) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) (tree113) <|
  .cons 5 4 1 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 (-1))
    (tree114) (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) <|
  .nil

theorem tree112_ok : chk tree112 true st108 4 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash (growOK_grow tree113_ok) <|
    deep_cons (growOK_grow tree114_ok) growOK_clash <|
    deep_nil

def tree108 : Tree := .grow 0 0 2 4 (V (-1) 0 (-1)) <|
  .cons 0 2 3 (mkMot 0 (-1) 0 0 0 1 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 0 1 0 1 0 0 0 0)
    (.clash 0 false (V 0 2 0) (V 1 (-1) (-1)) (2/3)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 2 4 (mkMot 1 0 0 0 1 0 0 0 1 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.twin 0) (tree109) <|
  .cons 0 3 2 (mkMot 1 0 0 0 0 (-1) 0 1 0 0 0 0) (mkMot 0 (-1) 0 0 0 (-1) (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) (.clash 0 false (V 0 (-2) 0) (V 1 1 (-1)) (2/3)) <|
  .cons 0 3 5 (mkMot 0 0 1 0 1 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 1 0 0 0 (-1) 0 0 0)
    (.clash 0 true (V 0 0 2) (V (9/8) 0 (-13/16)) (8/9)) (.clash 0 true (V 0 0 2) (V (5/4) 0 (-1/2)) (4/5)) <|
  .cons 0 4 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 1 0 0 0 (-1) 0 0 0 1 0 0 0)
    (tree112) (.twin 0) <|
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

theorem tree108_ok : chk tree108 true st107 3 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) (-1) (-1)) 1 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_twin (growOK_grow tree109_ok) <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons (growOK_grow tree112_ok) growOK_twin <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
    deep_cons growOK_clash growOK_clash <|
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

def tree117 : Tree := .grow 1 4 5 6 (V 1 1 0) <|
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

theorem tree117_ok : chk tree117 true st116 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree118 : Tree := .grow 1 4 5 6 (V 1 1 0) <|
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

theorem tree118_ok : chk tree118 true st116 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree116 : Tree := .grow 4 0 1 4 (V (-1) 1 0) <|
  .cons 0 1 2 (mkMot 0 0 (-1) 0 (-1) 0 (-1) 0 0 0 0 0) (mkMot 0 0 (-1) 1 0 0 0 1 0 0 0 0)
    (.twin 4) (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) <|
  .cons 0 1 4 (mkMot 0 0 (-1) 1 0 0 0 (-1) 0 0 0 0) (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0)
    (.clash 0 true (V 0 0 2) (V 1 1 (-1)) (2/3)) (.twin 4) <|
  .cons 3 2 1 (mkMot 0 0 1 (-1) 0 0 0 (-1) 0 (-1) 1 (-1)) (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1))
    (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) (tree117) <|
  .cons 5 4 1 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) (mkMot 0 0 1 (-1) 0 0 0 1 0 (-1) 1 (-1))
    (tree118) (.clash 3 true (V 1 (-1) (-1)) (V (-2) 0 0) (2/3)) <|
  .nil

theorem tree116_ok : chk tree116 true st115 4 (mkMot 0 0 (-1) 0 1 0 (-1) 0 0 0 0 0) 0 0 0 0 = true :=
  chk_grow (by decide +kernel) <|
    deep_cons growOK_twin growOK_clash <|
    deep_cons growOK_clash growOK_twin <|
    deep_cons growOK_clash (growOK_grow tree117_ok) <|
    deep_cons (growOK_grow tree118_ok) growOK_clash <|
    deep_nil

def tree120 : Tree := .grow 1 4 5 6 (V 1 1 0) <|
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

theorem tree120_ok : chk tree120 true st119 5 (mkMot 0 0 1 0 1 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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

def tree121 : Tree := .grow 1 4 5 6 (V 1 1 0) <|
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

theorem tree121_ok : chk tree121 true st119 5 (mkMot 0 0 1 0 (-1) 0 1 0 0 (-1) 1 (-1)) 4 0 0 0 = true :=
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
