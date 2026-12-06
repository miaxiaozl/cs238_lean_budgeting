import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L177 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op x y))
def L431 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op x (op y z))))
def L653 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op z y) x)))
def L754 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op x w) z)))
def L1458 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op y (op z y)))
def L1787 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op y w) w))
def L3058 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) y) y) x)
def L4065 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op (op (op x x) x) x)
def L4128 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op x y) x) y)
def L4351 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op z (op y y))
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

theorem c4351_754_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4351 A op → L754 A op) := by
  intro claim
  exact (by unfold L754; decide : ¬ L754 Bool m0) (claim Bool m0 (by unfold L4351; decide))
#print axioms c4351_754_disprove

theorem c4351_177_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4351 A op → L177 A op) := by
  intro claim
  exact (by unfold L177; decide : ¬ L177 Bool m0) (claim Bool m0 (by unfold L4351; decide))
#print axioms c4351_177_disprove

theorem c4351_3058_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4351 A op → L3058 A op) := by
  intro claim
  exact (by unfold L3058; decide : ¬ L3058 Bool m0) (claim Bool m0 (by unfold L4351; decide))
#print axioms c4351_3058_disprove

theorem c4351_1787_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4351 A op → L1787 A op) := by
  intro claim
  exact (by unfold L1787; decide : ¬ L1787 Bool m0) (claim Bool m0 (by unfold L4351; decide))
#print axioms c4351_1787_disprove

theorem c4351_653_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4351 A op → L653 A op) := by
  intro claim
  exact (by unfold L653; decide : ¬ L653 Bool m0) (claim Bool m0 (by unfold L4351; decide))
#print axioms c4351_653_disprove

theorem c4351_431_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4351 A op → L431 A op) := by
  intro claim
  exact (by unfold L431; decide : ¬ L431 Bool m0) (claim Bool m0 (by unfold L4351; decide))
#print axioms c4351_431_disprove

theorem c4351_1458_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4351 A op → L1458 A op) := by
  intro claim
  exact (by unfold L1458; decide : ¬ L1458 Bool m0) (claim Bool m0 (by unfold L4351; decide))
#print axioms c4351_1458_disprove
