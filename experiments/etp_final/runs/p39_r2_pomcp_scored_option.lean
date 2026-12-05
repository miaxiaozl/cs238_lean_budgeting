import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L158 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op x z))
def L328 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z x))
def L330 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z z))
def L698 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op z w) x)))
def L938 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y z) (op w x)))
def L1623 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op u x)))
def L2257 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op x y))) y)
def L2498 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x x) y)) z)
def L3217 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) z) y) w)
def L3333 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op z x)))
def L3664 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) (op x x))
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

theorem c3333_330_prove : (∀ (A : Type) (op : A → A → A), L3333 A op → L330 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z z))
#print axioms c3333_330_prove

theorem c3333_3664_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3333 A op → L3664 A op) := by
  intro claim
  exact (by unfold L3664; decide : ¬ L3664 Bool m3) (claim Bool m3 (by unfold L3333; decide))
#print axioms c3333_3664_disprove

theorem c3333_328_prove : (∀ (A : Type) (op : A → A → A), L3333 A op → L328 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z x))
#print axioms c3333_328_prove

theorem c3333_42_prove : (∀ (A : Type) (op : A → A → A), L3333 A op → L42 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y z)
#print axioms c3333_42_prove

theorem c3333_938_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3333 A op → L938 A op) := by
  intro claim
  exact (by unfold L938; decide : ¬ L938 Bool m0) (claim Bool m0 (by unfold L3333; decide))
#print axioms c3333_938_disprove

theorem c3333_3217_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3333 A op → L3217 A op) := by
  intro claim
  exact (by unfold L3217; decide : ¬ L3217 Bool m0) (claim Bool m0 (by unfold L3333; decide))
#print axioms c3333_3217_disprove

theorem c3333_1623_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3333 A op → L1623 A op) := by
  intro claim
  exact (by unfold L1623; decide : ¬ L1623 Bool m0) (claim Bool m0 (by unfold L3333; decide))
#print axioms c3333_1623_disprove

theorem c3333_698_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3333 A op → L698 A op) := by
  intro claim
  exact (by unfold L698; decide : ¬ L698 Bool m0) (claim Bool m0 (by unfold L3333; decide))
#print axioms c3333_698_disprove

theorem c3333_2498_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3333 A op → L2498 A op) := by
  intro claim
  exact (by unfold L2498; decide : ¬ L2498 Bool m0) (claim Bool m0 (by unfold L3333; decide))
#print axioms c3333_2498_disprove

theorem c3333_2257_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3333 A op → L2257 A op) := by
  intro claim
  exact (by unfold L2257; decide : ¬ L2257 Bool m0) (claim Bool m0 (by unfold L3333; decide))
#print axioms c3333_2257_disprove

theorem c3333_158_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3333 A op → L158 A op) := by
  intro claim
  exact (by unfold L158; decide : ¬ L158 Bool m0) (claim Bool m0 (by unfold L3333; decide))
#print axioms c3333_158_disprove
