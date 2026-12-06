import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L326 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y y))
def L914 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y x) (op z z)))
def L1496 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op y (op z z)))
def L2676 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op y z)) y)
def L2692 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op z w)) y)
def L2809 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op z y)) y)
def L2865 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op y x)) y) x)
def L3244 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) w) z)
def L3664 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) (op x x))
def L3715 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x x) (op y y))
def L3736 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op y y))
def L4520 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op x w) z)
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

theorem c3736_1496_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3736 A op → L1496 A op) := by
  intro claim
  exact (by unfold L1496; decide : ¬ L1496 Bool m0) (claim Bool m0 (by unfold L3736; decide))
#print axioms c3736_1496_disprove

theorem c3736_914_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3736 A op → L914 A op) := by
  intro claim
  exact (by unfold L914; decide : ¬ L914 Bool m0) (claim Bool m0 (by unfold L3736; decide))
#print axioms c3736_914_disprove

theorem c3736_2865_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3736 A op → L2865 A op) := by
  intro claim
  exact (by unfold L2865; decide : ¬ L2865 Bool m0) (claim Bool m0 (by unfold L3736; decide))
#print axioms c3736_2865_disprove

theorem c3736_2676_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3736 A op → L2676 A op) := by
  intro claim
  exact (by unfold L2676; decide : ¬ L2676 Bool m0) (claim Bool m0 (by unfold L3736; decide))
#print axioms c3736_2676_disprove

theorem c3736_2692_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3736 A op → L2692 A op) := by
  intro claim
  exact (by unfold L2692; decide : ¬ L2692 Bool m0) (claim Bool m0 (by unfold L3736; decide))
#print axioms c3736_2692_disprove

theorem c3736_2809_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3736 A op → L2809 A op) := by
  intro claim
  exact (by unfold L2809; decide : ¬ L2809 Bool m0) (claim Bool m0 (by unfold L3736; decide))
#print axioms c3736_2809_disprove

theorem c3736_3244_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3736 A op → L3244 A op) := by
  intro claim
  exact (by unfold L3244; decide : ¬ L3244 Bool m0) (claim Bool m0 (by unfold L3736; decide))
#print axioms c3736_3244_disprove

theorem c3736_326_prove : (∀ (A : Type) (op : A → A → A), L3736 A op → L326 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) (op v2 v2)) = (op v0 (op v2 v2)) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v2 v2 v2)))) (Eq.symm (h v0 (op v2 v2) v1)))
  have derived7 : ∀ v0 v1 : A, (op v0 v1) = (op v0 (op v1 v1)) := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (derived1 v0 v0 v1))
  exact (derived7 x y)
#print axioms c3736_326_prove

theorem c3736_3664_prove : (∀ (A : Type) (op : A → A → A), L3736 A op → L3664 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3736_3664_prove

theorem c3736_3715_prove : (∀ (A : Type) (op : A → A → A), L3736 A op → L3715 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3736_3715_prove
