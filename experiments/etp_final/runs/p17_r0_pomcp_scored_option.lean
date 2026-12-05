import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L70 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z z)))
def L153 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y x))
def L1371 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) y) y))
def L1631 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op (op x y) x))
def L1634 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op (op y x) x))
def L1640 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op (op y z) x))
def L1690 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op x z) w))
def L1762 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op x y) w))
def L2553 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y z) x)) w)
def L3052 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) x) y) x)
def L4361 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op x (op w u))
def L4417 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op z x) z)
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

theorem c1640_153_prove : (∀ (A : Type) (op : A → A → A), L1640 A op → L153 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) (op v1 v0)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) (op hole v0))) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 (op v1 v1) (op (op v0 v0) v1))))
  exact (Eq.symm (derived1 x y))
#print axioms c1640_153_prove

theorem c1640_1371_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1640 A op → L1371 A op) := by
  intro claim
  exact (by unfold L1371; decide : ¬ L1371 Bool m1) (claim Bool m1 (by unfold L1640; decide))
#print axioms c1640_1371_disprove

theorem c1640_1631_prove : (∀ (A : Type) (op : A → A → A), L1640 A op → L1631 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c1640_1631_prove

theorem c1640_1634_prove : (∀ (A : Type) (op : A → A → A), L1640 A op → L1634 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c1640_1634_prove

theorem c1640_2553_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1640 A op → L2553 A op) := by
  intro claim
  exact (by unfold L2553; decide : ¬ L2553 Bool m1) (claim Bool m1 (by unfold L1640; decide))
#print axioms c1640_2553_disprove

theorem c1640_1762_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1640 A op → L1762 A op) := by
  intro claim
  exact (by unfold L1762; decide : ¬ L1762 Bool m1) (claim Bool m1 (by unfold L1640; decide))
#print axioms c1640_1762_disprove

theorem c1640_3052_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1640 A op → L3052 A op) := by
  intro claim
  exact (by unfold L3052; decide : ¬ L3052 Bool m1) (claim Bool m1 (by unfold L1640; decide))
#print axioms c1640_3052_disprove

theorem c1640_1690_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1640 A op → L1690 A op) := by
  intro claim
  exact (by unfold L1690; decide : ¬ L1690 Bool m1) (claim Bool m1 (by unfold L1640; decide))
#print axioms c1640_1690_disprove

theorem c1640_4417_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1640 A op → L4417 A op) := by
  intro claim
  exact (by unfold L4417; decide : ¬ L4417 Bool m1) (claim Bool m1 (by unfold L1640; decide))
#print axioms c1640_4417_disprove

theorem c1640_70_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1640 A op → L70 A op) := by
  intro claim
  exact (by unfold L70; decide : ¬ L70 Bool m1) (claim Bool m1 (by unfold L1640; decide))
#print axioms c1640_70_disprove

theorem c1640_4361_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1640 A op → L4361 A op) := by
  intro claim
  exact (by unfold L4361; decide : ¬ L4361 Bool m1) (claim Bool m1 (by unfold L1640; decide))
#print axioms c1640_4361_disprove
