import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L1272 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y z) w) z))
def L1565 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op x (op w y)))
def L2035 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op (op x x) x) (op x x))
def L2060 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) y) (op x x))
def L2088 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) x) (op x y))
def L2624 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) y)) y)
def L3830 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z z) (op z w))
def L3912 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op z w)) w)
def L4224 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z y) w) u)
def L4403 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op x z) z)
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

theorem c2060_2035_prove : (∀ (A : Type) (op : A → A → A), L2060 A op → L2035 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c2060_2035_prove

theorem c2060_2624_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2060 A op → L2624 A op) := by
  intro claim
  exact (by unfold L2624; decide : ¬ L2624 Bool m5) (claim Bool m5 (by unfold L2060; decide))
#print axioms c2060_2624_disprove

theorem c2060_1272_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2060 A op → L1272 A op) := by
  intro claim
  exact (by unfold L1272; decide : ¬ L1272 Bool m5) (claim Bool m5 (by unfold L2060; decide))
#print axioms c2060_1272_disprove

theorem c2060_4403_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2060 A op → L4403 A op) := by
  intro claim
  exact (by unfold L4403; decide : ¬ L4403 Bool m5) (claim Bool m5 (by unfold L2060; decide))
#print axioms c2060_4403_disprove

theorem c2060_3912_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2060 A op → L3912 A op) := by
  intro claim
  exact (by unfold L3912; decide : ¬ L3912 Bool m5) (claim Bool m5 (by unfold L2060; decide))
#print axioms c2060_3912_disprove

theorem c2060_4224_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2060 A op → L4224 A op) := by
  intro claim
  exact (by unfold L4224; decide : ¬ L4224 Bool m5) (claim Bool m5 (by unfold L2060; decide))
#print axioms c2060_4224_disprove

theorem c2060_1565_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2060 A op → L1565 A op) := by
  intro claim
  exact (by unfold L1565; decide : ¬ L1565 Bool m5) (claim Bool m5 (by unfold L2060; decide))
#print axioms c2060_1565_disprove

theorem c2060_2088_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2060 A op → L2088 A op) := by
  intro claim
  exact (by unfold L2088; decide : ¬ L2088 Bool m5) (claim Bool m5 (by unfold L2060; decide))
#print axioms c2060_2088_disprove

theorem c2060_3830_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2060 A op → L3830 A op) := by
  intro claim
  exact (by unfold L3830; decide : ¬ L3830 Bool m5) (claim Bool m5 (by unfold L2060; decide))
#print axioms c2060_3830_disprove
