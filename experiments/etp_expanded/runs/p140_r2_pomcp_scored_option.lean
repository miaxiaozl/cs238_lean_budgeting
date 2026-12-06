import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L367 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y y) x)
def L433 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op x (op z y))))
def L2032 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op u w))
def L2250 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x (op y z))) y)
def L3565 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z x) x))
def L3848 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op z z))
def L3890 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y (op y y)) x)
def L4162 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y x) z) z)
def L4665 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op z y) x)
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

theorem c3890_433_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3890 A op → L433 A op) := by
  intro claim
  exact (by unfold L433; decide : ¬ L433 Bool m0) (claim Bool m0 (by unfold L3890; decide))
#print axioms c3890_433_disprove

theorem c3890_2250_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3890 A op → L2250 A op) := by
  intro claim
  exact (by unfold L2250; decide : ¬ L2250 Bool m0) (claim Bool m0 (by unfold L3890; decide))
#print axioms c3890_2250_disprove

theorem c3890_2032_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3890 A op → L2032 A op) := by
  intro claim
  exact (by unfold L2032; decide : ¬ L2032 Bool m0) (claim Bool m0 (by unfold L3890; decide))
#print axioms c3890_2032_disprove

theorem c3890_4665_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3890 A op → L4665 A op) := by
  intro claim
  exact (by unfold L4665; decide : ¬ L4665 Bool m1) (claim Bool m1 (by unfold L3890; decide))
#print axioms c3890_4665_disprove

theorem c3890_367_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3890 A op → L367 A op) := by
  intro claim
  exact (by unfold L367; decide : ¬ L367 Bool m1) (claim Bool m1 (by unfold L3890; decide))
#print axioms c3890_367_disprove

theorem c3890_3848_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3890 A op → L3848 A op) := by
  intro claim
  exact (by unfold L3848; decide : ¬ L3848 Bool m1) (claim Bool m1 (by unfold L3890; decide))
#print axioms c3890_3848_disprove

theorem c3890_4162_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3890 A op → L4162 A op) := by
  intro claim
  exact (by unfold L4162; decide : ¬ L4162 Bool m1) (claim Bool m1 (by unfold L3890; decide))
#print axioms c3890_4162_disprove

theorem c3890_3565_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3890 A op → L3565 A op) := by
  intro claim
  exact (by unfold L3565; decide : ¬ L3565 Bool m1) (claim Bool m1 (by unfold L3890; decide))
#print axioms c3890_3565_disprove
