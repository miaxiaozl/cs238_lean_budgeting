import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L523 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op z (op x w))))
def L1300 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x z) y) y))
def L1685 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op (op x y) y))
def L1865 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y y)) (op z z))
def L2421 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w y))) y)
def L2527 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x z) w)) z)
def L2623 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) y)) x)
def L2828 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w y)) z)
def L3940 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z y)) z)
def L3944 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z z)) z)
def L3948 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op z w)) z)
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

theorem c3948_3940_prove : (∀ (A : Type) (op : A → A → A), L3948 A op → L3940 A op) := by
  intro A op h x y z
  exact (h y x y z)
#print axioms c3948_3940_prove

theorem c3948_2828_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3948 A op → L2828 A op) := by
  intro claim
  exact (by unfold L2828; decide : ¬ L2828 Bool m0) (claim Bool m0 (by unfold L3948; decide))
#print axioms c3948_2828_disprove

theorem c3948_2623_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3948 A op → L2623 A op) := by
  intro claim
  exact (by unfold L2623; decide : ¬ L2623 Bool m0) (claim Bool m0 (by unfold L3948; decide))
#print axioms c3948_2623_disprove

theorem c3948_1300_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3948 A op → L1300 A op) := by
  intro claim
  exact (by unfold L1300; decide : ¬ L1300 Bool m0) (claim Bool m0 (by unfold L3948; decide))
#print axioms c3948_1300_disprove

theorem c3948_523_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3948 A op → L523 A op) := by
  intro claim
  exact (by unfold L523; decide : ¬ L523 Bool m0) (claim Bool m0 (by unfold L3948; decide))
#print axioms c3948_523_disprove

theorem c3948_3944_prove : (∀ (A : Type) (op : A → A → A), L3948 A op → L3944 A op) := by
  intro A op h x y z
  exact (h z x y z)
#print axioms c3948_3944_prove

theorem c3948_42_prove : (∀ (A : Type) (op : A → A → A), L3948 A op → L42 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y z)
#print axioms c3948_42_prove

theorem c3948_1865_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3948 A op → L1865 A op) := by
  intro claim
  exact (by unfold L1865; decide : ¬ L1865 Bool m0) (claim Bool m0 (by unfold L3948; decide))
#print axioms c3948_1865_disprove

theorem c3948_2421_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3948 A op → L2421 A op) := by
  intro claim
  exact (by unfold L2421; decide : ¬ L2421 Bool m0) (claim Bool m0 (by unfold L3948; decide))
#print axioms c3948_2421_disprove

theorem c3948_2527_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3948 A op → L2527 A op) := by
  intro claim
  exact (by unfold L2527; decide : ¬ L2527 Bool m0) (claim Bool m0 (by unfold L3948; decide))
#print axioms c3948_2527_disprove

theorem c3948_1685_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3948 A op → L1685 A op) := by
  intro claim
  exact (by unfold L1685; decide : ¬ L1685 Bool m0) (claim Bool m0 (by unfold L3948; decide))
#print axioms c3948_1685_disprove
