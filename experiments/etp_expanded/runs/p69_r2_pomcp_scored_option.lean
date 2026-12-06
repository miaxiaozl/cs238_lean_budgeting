import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L1339 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op y z) y) w))
def L1547 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op z (op w x)))
def L1555 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op x (op x w)))
def L1979 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op y x))
def L2072 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) (op x z))
def L2458 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y x) x)) z)
def L3253 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x (op x x)))
def L3254 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x (op x y)))
def L4270 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op x (op y y))
def L4341 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op x (op z z))
def L4581 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op w u) u)
def m0 (a b : Bool) := if a then (if b then false else false) else (if b then false else false)
def m1 (a b : Bool) := if a then (if b then false else false) else (if b then false else true)
def m2 (a b : Bool) := if a then (if b then false else false) else (if b then true else false)
def m3 (a b : Bool) := if a then (if b then false else false) else (if b then true else true)
def m4 (a b : Bool) := if a then (if b then false else true) else (if b then false else false)
def m5 (a b : Bool) := if a then (if b then false else true) else (if b then false else true)
def m6 (a b : Bool) := if a then (if b then false else true) else (if b then true else false)
def m7 (a b : Bool) := if a then (if b then false else true) else (if b then true else true)
def m8 (a b : Bool) := if a then (if b then true else false) else (if b then false else false)
def m9 (a b : Bool) := if a then (if b then true else false) else (if b then false else true)
def m10 (a b : Bool) := if a then (if b then true else false) else (if b then true else false)
def m11 (a b : Bool) := if a then (if b then true else false) else (if b then true else true)
def m12 (a b : Bool) := if a then (if b then true else true) else (if b then false else false)
def m13 (a b : Bool) := if a then (if b then true else true) else (if b then false else true)
def m14 (a b : Bool) := if a then (if b then true else true) else (if b then true else false)
def m15 (a b : Bool) := if a then (if b then true else true) else (if b then true else true)

theorem c4341_4270_prove : (∀ (A : Type) (op : A → A → A), L4341 A op → L4270 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c4341_4270_prove

theorem c4341_1979_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4341 A op → L1979 A op) := by
  intro claim
  exact (by unfold L1979; decide : ¬ L1979 Bool m0) (claim Bool m0 (by unfold L4341; decide))
#print axioms c4341_1979_disprove

theorem c4341_4581_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4341 A op → L4581 A op) := by
  intro claim
  exact (by unfold L4581; decide : ¬ L4581 Bool m2) (claim Bool m2 (by unfold L4341; decide))
#print axioms c4341_4581_disprove

theorem c4341_2458_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4341 A op → L2458 A op) := by
  intro claim
  exact (by unfold L2458; decide : ¬ L2458 Bool m0) (claim Bool m0 (by unfold L4341; decide))
#print axioms c4341_2458_disprove

theorem c4341_1547_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4341 A op → L1547 A op) := by
  intro claim
  exact (by unfold L1547; decide : ¬ L1547 Bool m0) (claim Bool m0 (by unfold L4341; decide))
#print axioms c4341_1547_disprove

theorem c4341_1339_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4341 A op → L1339 A op) := by
  intro claim
  exact (by unfold L1339; decide : ¬ L1339 Bool m0) (claim Bool m0 (by unfold L4341; decide))
#print axioms c4341_1339_disprove

theorem c4341_2072_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4341 A op → L2072 A op) := by
  intro claim
  exact (by unfold L2072; decide : ¬ L2072 Bool m0) (claim Bool m0 (by unfold L4341; decide))
#print axioms c4341_2072_disprove

theorem c4341_1555_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4341 A op → L1555 A op) := by
  intro claim
  exact (by unfold L1555; decide : ¬ L1555 Bool m0) (claim Bool m0 (by unfold L4341; decide))
#print axioms c4341_1555_disprove

theorem c4341_3254_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4341 A op → L3254 A op) := by
  intro claim
  exact (by unfold L3254; decide : ¬ L3254 Bool m2) (claim Bool m2 (by unfold L4341; decide))
#print axioms c4341_3254_disprove
