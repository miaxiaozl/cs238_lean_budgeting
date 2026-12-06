import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L339 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z y))
def L355 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w y))
def L552 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op x (op w w))))
def L1154 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x z)) x))
def L1506 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op z x)))
def L1923 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y x)) (op x z))
def L2950 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op y y)) y) y)
def L3691 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y y) (op z y))
def L3781 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) (op w y))
def L3816 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z y) (op w z))
def L4426 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op (op z z) w)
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

theorem c3781_1154_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3781 A op → L1154 A op) := by
  intro claim
  exact (by unfold L1154; decide : ¬ L1154 Bool m0) (claim Bool m0 (by unfold L3781; decide))
#print axioms c3781_1154_disprove

theorem c3781_3816_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3781 A op → L3816 A op) := by
  intro claim
  exact (by unfold L3816; decide : ¬ L3816 Bool m10) (claim Bool m10 (by unfold L3781; decide))
#print axioms c3781_3816_disprove

theorem c3781_339_prove : (∀ (A : Type) (op : A → A → A), L3781 A op → L339 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v1 v0) (op v3 v1) v2))
  exact (derived8 x y y z)
#print axioms c3781_339_prove

theorem c3781_45_prove : (∀ (A : Type) (op : A → A → A), L3781 A op → L45 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  exact (derived1 x y z)
#print axioms c3781_45_prove

theorem c3781_355_prove : (∀ (A : Type) (op : A → A → A), L3781 A op → L355 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v1 v0) (op v3 v1) v2))
  exact (derived8 x y z w)
#print axioms c3781_355_prove

theorem c3781_1923_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3781 A op → L1923 A op) := by
  intro claim
  exact (by unfold L1923; decide : ¬ L1923 Bool m0) (claim Bool m0 (by unfold L3781; decide))
#print axioms c3781_1923_disprove

theorem c3781_2950_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3781 A op → L2950 A op) := by
  intro claim
  exact (by unfold L2950; decide : ¬ L2950 Bool m0) (claim Bool m0 (by unfold L3781; decide))
#print axioms c3781_2950_disprove

theorem c3781_552_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3781 A op → L552 A op) := by
  intro claim
  exact (by unfold L552; decide : ¬ L552 Bool m0) (claim Bool m0 (by unfold L3781; decide))
#print axioms c3781_552_disprove

theorem c3781_1506_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3781 A op → L1506 A op) := by
  intro claim
  exact (by unfold L1506; decide : ¬ L1506 Bool m0) (claim Bool m0 (by unfold L3781; decide))
#print axioms c3781_1506_disprove

theorem c3781_4426_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3781 A op → L4426 A op) := by
  intro claim
  exact (by unfold L4426; decide : ¬ L4426 Bool m10) (claim Bool m10 (by unfold L3781; decide))
#print axioms c3781_4426_disprove

theorem c3781_3691_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3781 A op → L3691 A op) := by
  intro claim
  exact (by unfold L3691; decide : ¬ L3691 Bool m10) (claim Bool m10 (by unfold L3781; decide))
#print axioms c3781_3691_disprove
