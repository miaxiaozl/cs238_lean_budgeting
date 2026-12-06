import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L225 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) y)
def L279 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) z) w)
def L341 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z w))
def L350 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z x))
def L353 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z w))
def L1401 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) x) y))
def L2367 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op x x))) w)
def L2559 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) z)) y)
def L2822 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w x)) y)
def L3013 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) y) z)
def L3130 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) z) x)
def L4298 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op y (op z w))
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

theorem c4298_279_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4298 A op → L279 A op) := by
  intro claim
  exact (by unfold L279; decide : ¬ L279 Bool m0) (claim Bool m0 (by unfold L4298; decide))
#print axioms c4298_279_disprove

theorem c4298_225_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4298 A op → L225 A op) := by
  intro claim
  exact (by unfold L225; decide : ¬ L225 Bool m0) (claim Bool m0 (by unfold L4298; decide))
#print axioms c4298_225_disprove

theorem c4298_3013_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4298 A op → L3013 A op) := by
  intro claim
  exact (by unfold L3013; decide : ¬ L3013 Bool m0) (claim Bool m0 (by unfold L4298; decide))
#print axioms c4298_3013_disprove

theorem c4298_1401_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4298 A op → L1401 A op) := by
  intro claim
  exact (by unfold L1401; decide : ¬ L1401 Bool m0) (claim Bool m0 (by unfold L4298; decide))
#print axioms c4298_1401_disprove

theorem c4298_3130_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4298 A op → L3130 A op) := by
  intro claim
  exact (by unfold L3130; decide : ¬ L3130 Bool m0) (claim Bool m0 (by unfold L4298; decide))
#print axioms c4298_3130_disprove

theorem c4298_2367_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4298 A op → L2367 A op) := by
  intro claim
  exact (by unfold L2367; decide : ¬ L2367 Bool m0) (claim Bool m0 (by unfold L4298; decide))
#print axioms c4298_2367_disprove

theorem c4298_2822_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4298 A op → L2822 A op) := by
  intro claim
  exact (by unfold L2822; decide : ¬ L2822 Bool m0) (claim Bool m0 (by unfold L4298; decide))
#print axioms c4298_2822_disprove

theorem c4298_2559_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4298 A op → L2559 A op) := by
  intro claim
  exact (by unfold L2559; decide : ¬ L2559 Bool m0) (claim Bool m0 (by unfold L4298; decide))
#print axioms c4298_2559_disprove
