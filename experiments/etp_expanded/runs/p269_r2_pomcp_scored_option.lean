import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L330 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z z))
def L1470 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z (op z y)))
def L1906 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) (op x z))
def L1953 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y z)) (op w x))
def L2449 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x y) y)) x)
def L2902 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op x x)) y) x)
def L3333 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op z x)))
def L3336 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op z (op z w)))
def L3724 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) (op y x))
def L3908 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op z z)) w)
def L4292 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op y (op x z))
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

theorem c3336_4292_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3336 A op → L4292 A op) := by
  intro claim
  exact (by unfold L4292; decide : ¬ L4292 Bool m3) (claim Bool m3 (by unfold L3336; decide))
#print axioms c3336_4292_disprove

theorem c3336_330_prove : (∀ (A : Type) (op : A → A → A), L3336 A op → L330 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y (op z z))
#print axioms c3336_330_prove

theorem c3336_2902_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3336 A op → L2902 A op) := by
  intro claim
  exact (by unfold L2902; decide : ¬ L2902 Bool m0) (claim Bool m0 (by unfold L3336; decide))
#print axioms c3336_2902_disprove

theorem c3336_3333_prove : (∀ (A : Type) (op : A → A → A), L3336 A op → L3333 A op) := by
  intro A op h x y z
  exact (h x x y z)
#print axioms c3336_3333_prove

theorem c3336_1953_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3336 A op → L1953 A op) := by
  intro claim
  exact (by unfold L1953; decide : ¬ L1953 Bool m0) (claim Bool m0 (by unfold L3336; decide))
#print axioms c3336_1953_disprove

theorem c3336_42_prove : (∀ (A : Type) (op : A → A → A), L3336 A op → L42 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x y z)
#print axioms c3336_42_prove

theorem c3336_3724_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3336 A op → L3724 A op) := by
  intro claim
  exact (by unfold L3724; decide : ¬ L3724 Bool m3) (claim Bool m3 (by unfold L3336; decide))
#print axioms c3336_3724_disprove

theorem c3336_2449_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3336 A op → L2449 A op) := by
  intro claim
  exact (by unfold L2449; decide : ¬ L2449 Bool m0) (claim Bool m0 (by unfold L3336; decide))
#print axioms c3336_2449_disprove

theorem c3336_1470_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3336 A op → L1470 A op) := by
  intro claim
  exact (by unfold L1470; decide : ¬ L1470 Bool m0) (claim Bool m0 (by unfold L3336; decide))
#print axioms c3336_1470_disprove

theorem c3336_3908_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3336 A op → L3908 A op) := by
  intro claim
  exact (by unfold L3908; decide : ¬ L3908 Bool m3) (claim Bool m3 (by unfold L3336; decide))
#print axioms c3336_3908_disprove

theorem c3336_1906_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3336 A op → L1906 A op) := by
  intro claim
  exact (by unfold L1906; decide : ¬ L1906 Bool m0) (claim Bool m0 (by unfold L3336; decide))
#print axioms c3336_1906_disprove
