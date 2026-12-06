import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L404 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) z)
def L446 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z (op x x))))
def L671 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op x y) z)))
def L758 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y x) y)))
def L1700 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op y z) w))
def L1712 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z z) w))
def L1987 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) (op w x))
def L2791 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y y)) x)
def L2820 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op z w)) u)
def L3465 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op y y) y))
def L3575 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z z) z))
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

theorem c3575_671_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L671 A op) := by
  intro claim
  exact (by unfold L671; decide : ¬ L671 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_671_disprove

theorem c3575_1712_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L1712 A op) := by
  intro claim
  exact (by unfold L1712; decide : ¬ L1712 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_1712_disprove

theorem c3575_1987_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L1987 A op) := by
  intro claim
  exact (by unfold L1987; decide : ¬ L1987 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_1987_disprove

theorem c3575_446_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L446 A op) := by
  intro claim
  exact (by unfold L446; decide : ¬ L446 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_446_disprove

theorem c3575_758_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L758 A op) := by
  intro claim
  exact (by unfold L758; decide : ¬ L758 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_758_disprove

theorem c3575_2820_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L2820 A op) := by
  intro claim
  exact (by unfold L2820; decide : ¬ L2820 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_2820_disprove

theorem c3575_1700_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L1700 A op) := by
  intro claim
  exact (by unfold L1700; decide : ¬ L1700 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_1700_disprove

theorem c3575_2791_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L2791 A op) := by
  intro claim
  exact (by unfold L2791; decide : ¬ L2791 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_2791_disprove
