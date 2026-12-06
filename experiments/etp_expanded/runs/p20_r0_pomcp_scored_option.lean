import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L162 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z x))
def L524 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op y x))))
def L1076 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x (op x y)) y))
def L1441 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op x (op x x)))
def L1447 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op x (op z x)))
def L1671 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op z y) w))
def L2322 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op z w))) x)
def L3795 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op z z))
def L4085 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y x) y) z)
def L4308 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op z (op z w))
def L4385 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op (op y x) x)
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

theorem c1447_1076_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1447 A op → L1076 A op) := by
  intro claim
  exact (by unfold L1076; decide : ¬ L1076 Bool m3) (claim Bool m3 (by unfold L1447; decide))
#print axioms c1447_1076_disprove

theorem c1447_1441_prove : (∀ (A : Type) (op : A → A → A), L1447 A op → L1441 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c1447_1441_prove

theorem c1447_2322_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1447 A op → L2322 A op) := by
  intro claim
  exact (by unfold L2322; decide : ¬ L2322 Bool m3) (claim Bool m3 (by unfold L1447; decide))
#print axioms c1447_2322_disprove

theorem c1447_4085_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1447 A op → L4085 A op) := by
  intro claim
  exact (by unfold L4085; decide : ¬ L4085 Bool m3) (claim Bool m3 (by unfold L1447; decide))
#print axioms c1447_4085_disprove

theorem c1447_524_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1447 A op → L524 A op) := by
  intro claim
  exact (by unfold L524; decide : ¬ L524 Bool m3) (claim Bool m3 (by unfold L1447; decide))
#print axioms c1447_524_disprove

theorem c1447_3795_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1447 A op → L3795 A op) := by
  intro claim
  exact (by unfold L3795; decide : ¬ L3795 Bool m3) (claim Bool m3 (by unfold L1447; decide))
#print axioms c1447_3795_disprove

theorem c1447_4385_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1447 A op → L4385 A op) := by
  intro claim
  exact (by unfold L4385; decide : ¬ L4385 Bool m3) (claim Bool m3 (by unfold L1447; decide))
#print axioms c1447_4385_disprove

theorem c1447_4308_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1447 A op → L4308 A op) := by
  intro claim
  exact (by unfold L4308; decide : ¬ L4308 Bool m3) (claim Bool m3 (by unfold L1447; decide))
#print axioms c1447_4308_disprove

theorem c1447_1671_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1447 A op → L1671 A op) := by
  intro claim
  exact (by unfold L1671; decide : ¬ L1671 Bool m10) (claim Bool m10 (by unfold L1447; decide))
#print axioms c1447_1671_disprove
