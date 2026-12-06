import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L50 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op y y)))
def L1197 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w x)) x))
def L1502 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op y x)))
def L1797 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z z) x))
def L1862 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y y)) (op y z))
def L1950 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op z y))
def L2568 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) x)) y)
def L3026 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) x) z)
def L3524 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op y z) x))
def L3525 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op y z) y))
def L3527 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op y z) w))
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

theorem c3527_3524_prove : (∀ (A : Type) (op : A → A → A), L3527 A op → L3524 A op) := by
  intro A op h x y z
  exact (h x x y z)
#print axioms c3527_3524_prove

theorem c3527_3525_prove : (∀ (A : Type) (op : A → A → A), L3527 A op → L3525 A op) := by
  intro A op h x y z
  exact (h y x y z)
#print axioms c3527_3525_prove

theorem c3527_1797_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3527 A op → L1797 A op) := by
  intro claim
  exact (by unfold L1797; decide : ¬ L1797 Bool m0) (claim Bool m0 (by unfold L3527; decide))
#print axioms c3527_1797_disprove

theorem c3527_1197_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3527 A op → L1197 A op) := by
  intro claim
  exact (by unfold L1197; decide : ¬ L1197 Bool m0) (claim Bool m0 (by unfold L3527; decide))
#print axioms c3527_1197_disprove

theorem c3527_1950_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3527 A op → L1950 A op) := by
  intro claim
  exact (by unfold L1950; decide : ¬ L1950 Bool m0) (claim Bool m0 (by unfold L3527; decide))
#print axioms c3527_1950_disprove

theorem c3527_1502_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3527 A op → L1502 A op) := by
  intro claim
  exact (by unfold L1502; decide : ¬ L1502 Bool m0) (claim Bool m0 (by unfold L3527; decide))
#print axioms c3527_1502_disprove

theorem c3527_3026_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3527 A op → L3026 A op) := by
  intro claim
  exact (by unfold L3026; decide : ¬ L3026 Bool m0) (claim Bool m0 (by unfold L3527; decide))
#print axioms c3527_3026_disprove

theorem c3527_2568_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3527 A op → L2568 A op) := by
  intro claim
  exact (by unfold L2568; decide : ¬ L2568 Bool m0) (claim Bool m0 (by unfold L3527; decide))
#print axioms c3527_2568_disprove

theorem c3527_50_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3527 A op → L50 A op) := by
  intro claim
  exact (by unfold L50; decide : ¬ L50 Bool m0) (claim Bool m0 (by unfold L3527; decide))
#print axioms c3527_50_disprove

theorem c3527_1862_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3527 A op → L1862 A op) := by
  intro claim
  exact (by unfold L1862; decide : ¬ L1862 Bool m0) (claim Bool m0 (by unfold L3527; decide))
#print axioms c3527_1862_disprove
