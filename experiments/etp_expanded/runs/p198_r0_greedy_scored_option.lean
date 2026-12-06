import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2349 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z x))) z)
def L3157 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) y) z) z)
def L3457 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op x x) y))
def L3488 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op y z) y))
def L3550 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op x y) z))
def L3593 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op x z) w))
def L4067 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) x)
def L4171 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y y) z) y)
def L4497 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op z z) x)
def L4505 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y y)) = (op (op z w) u)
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

theorem c3457_3157_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3457 A op → L3157 A op) := by
  intro claim
  exact (by unfold L3157; decide : ¬ L3157 Bool m0) (claim Bool m0 (by unfold L3457; decide))
#print axioms c3457_3157_disprove

theorem c3457_4505_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3457 A op → L4505 A op) := by
  intro claim
  exact (by unfold L4505; decide : ¬ L4505 Bool m1) (claim Bool m1 (by unfold L3457; decide))
#print axioms c3457_4505_disprove

theorem c3457_3488_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3457 A op → L3488 A op) := by
  intro claim
  exact (by unfold L3488; decide : ¬ L3488 Bool m1) (claim Bool m1 (by unfold L3457; decide))
#print axioms c3457_3488_disprove

theorem c3457_3550_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3457 A op → L3550 A op) := by
  intro claim
  exact (by unfold L3550; decide : ¬ L3550 Bool m1) (claim Bool m1 (by unfold L3457; decide))
#print axioms c3457_3550_disprove

theorem c3457_3593_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3457 A op → L3593 A op) := by
  intro claim
  exact (by unfold L3593; decide : ¬ L3593 Bool m1) (claim Bool m1 (by unfold L3457; decide))
#print axioms c3457_3593_disprove

theorem c3457_2349_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3457 A op → L2349 A op) := by
  intro claim
  exact (by unfold L2349; decide : ¬ L2349 Bool m0) (claim Bool m0 (by unfold L3457; decide))
#print axioms c3457_2349_disprove

theorem c3457_4497_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3457 A op → L4497 A op) := by
  intro claim
  exact (by unfold L4497; decide : ¬ L4497 Bool m1) (claim Bool m1 (by unfold L3457; decide))
#print axioms c3457_4497_disprove

theorem c3457_4171_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3457 A op → L4171 A op) := by
  intro claim
  exact (by unfold L4171; decide : ¬ L4171 Bool m1) (claim Bool m1 (by unfold L3457; decide))
#print axioms c3457_4171_disprove
