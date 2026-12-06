import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L221 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x y)) x)
def L407 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) y)
def L879 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x y) (op x x)))
def L1021 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x (op x x)) y))
def L1196 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op z w)) u))
def L1890 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x x)) (op z x))
def L1962 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op y x))
def L2910 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op x y)) x) y)
def L3980 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z z)) y)
def L4196 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) y) y)
def L4204 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z x) w) y)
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

theorem c3980_407_prove : (∀ (A : Type) (op : A → A → A), L3980 A op → L407 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op z w))
#print axioms c3980_407_prove

theorem c407_4204_prove : (∀ (A : Type) (op : A → A → A), L407 A op → L4204 A op) := by
  intro A op h w x y z
  exact (h w x y (op z x))
#print axioms c407_4204_prove

theorem c3980_4204_prove : (∀ (A : Type) (op : A → A → A), L3980 A op → L4204 A op) := fun A op h => c407_4204_prove A op (c3980_407_prove A op h)
#print axioms c3980_4204_prove

theorem c3980_4196_prove : (∀ (A : Type) (op : A → A → A), L3980 A op → L4196 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op (op z x) y))
#print axioms c3980_4196_prove

theorem c3980_45_prove : (∀ (A : Type) (op : A → A → A), L3980 A op → L45 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y z)
#print axioms c3980_45_prove

theorem c3980_1890_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3980 A op → L1890 A op) := by
  intro claim
  exact (by unfold L1890; decide : ¬ L1890 Bool m0) (claim Bool m0 (by unfold L3980; decide))
#print axioms c3980_1890_disprove

theorem c3980_221_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3980 A op → L221 A op) := by
  intro claim
  exact (by unfold L221; decide : ¬ L221 Bool m0) (claim Bool m0 (by unfold L3980; decide))
#print axioms c3980_221_disprove

theorem c45_4204_prove : (∀ (A : Type) (op : A → A → A), L45 A op → L4204 A op) := by
  intro A op h w x y z
  exact (h x y (op (op z x) w))
#print axioms c45_4204_prove

theorem c3980_1021_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3980 A op → L1021 A op) := by
  intro claim
  exact (by unfold L1021; decide : ¬ L1021 Bool m0) (claim Bool m0 (by unfold L3980; decide))
#print axioms c3980_1021_disprove

theorem c3980_879_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3980 A op → L879 A op) := by
  intro claim
  exact (by unfold L879; decide : ¬ L879 Bool m0) (claim Bool m0 (by unfold L3980; decide))
#print axioms c3980_879_disprove

theorem c3980_1196_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3980 A op → L1196 A op) := by
  intro claim
  exact (by unfold L1196; decide : ¬ L1196 Bool m0) (claim Bool m0 (by unfold L3980; decide))
#print axioms c3980_1196_disprove

theorem c3980_1962_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3980 A op → L1962 A op) := by
  intro claim
  exact (by unfold L1962; decide : ¬ L1962 Bool m0) (claim Bool m0 (by unfold L3980; decide))
#print axioms c3980_1962_disprove

theorem c3980_2910_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3980 A op → L2910 A op) := by
  intro claim
  exact (by unfold L2910; decide : ¬ L2910 Bool m0) (claim Bool m0 (by unfold L3980; decide))
#print axioms c3980_2910_disprove
