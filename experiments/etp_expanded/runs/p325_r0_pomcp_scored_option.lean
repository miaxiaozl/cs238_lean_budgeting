import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L1239 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op y x) x) y))
def L1654 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op (op y x) x))
def L1703 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op z x) z))
def L2606 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) y)) y)
def L2642 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) u)) u)
def L3474 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op (op x y) x))
def L3607 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y z) x))
def L4055 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w w)) y)
def L4423 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op z z) x)
def L4667 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) y) = (op (op z y) w)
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

theorem c3607_3474_prove : (∀ (A : Type) (op : A → A → A), L3607 A op → L3474 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3607_3474_prove

theorem c3607_1239_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3607 A op → L1239 A op) := by
  intro claim
  exact (by unfold L1239; decide : ¬ L1239 Bool m0) (claim Bool m0 (by unfold L3607; decide))
#print axioms c3607_1239_disprove

theorem c3607_1703_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3607 A op → L1703 A op) := by
  intro claim
  exact (by unfold L1703; decide : ¬ L1703 Bool m0) (claim Bool m0 (by unfold L3607; decide))
#print axioms c3607_1703_disprove

theorem c3607_4667_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3607 A op → L4667 A op) := by
  intro claim
  exact (by unfold L4667; decide : ¬ L4667 Bool m6) (claim Bool m6 (by unfold L3607; decide))
#print axioms c3607_4667_disprove

theorem c3607_2642_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3607 A op → L2642 A op) := by
  intro claim
  exact (by unfold L2642; decide : ¬ L2642 Bool m0) (claim Bool m0 (by unfold L3607; decide))
#print axioms c3607_2642_disprove

theorem c3607_1654_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3607 A op → L1654 A op) := by
  intro claim
  exact (by unfold L1654; decide : ¬ L1654 Bool m0) (claim Bool m0 (by unfold L3607; decide))
#print axioms c3607_1654_disprove

theorem c3607_2606_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3607 A op → L2606 A op) := by
  intro claim
  exact (by unfold L2606; decide : ¬ L2606 Bool m0) (claim Bool m0 (by unfold L3607; decide))
#print axioms c3607_2606_disprove

theorem c3607_4055_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3607 A op → L4055 A op) := by
  intro claim
  exact (by unfold L4055; decide : ¬ L4055 Bool m6) (claim Bool m6 (by unfold L3607; decide))
#print axioms c3607_4055_disprove

theorem c3607_4423_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3607 A op → L4423 A op) := by
  intro claim
  exact (by unfold L4423; decide : ¬ L4423 Bool m6) (claim Bool m6 (by unfold L3607; decide))
#print axioms c3607_4423_disprove
