import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L146 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) x))
def L245 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) w)
def L1270 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y z) w) x))
def L1420 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) u) x))
def L2589 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) y)) y)
def L2887 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) y) y)
def L3497 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op z y) z))
def L3629 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op z w) y))
def L3790 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op y y))
def L3900 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op z x)) w)
def L4302 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op z (op x w))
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

theorem c1420_146_prove : (∀ (A : Type) (op : A → A → A), L1420 A op → L146 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v0 v0 v1 (op v0 v0) v0)))) (Eq.symm (h (op (op (op v0 v0) v0) v1) v0 v2 v0 v0)))
  exact (Eq.symm (derived1 y (op z w) x))
#print axioms c1420_146_prove

theorem c1420_2887_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1420 A op → L2887 A op) := by
  intro claim
  exact (by unfold L2887; decide : ¬ L2887 Bool m5) (claim Bool m5 (by unfold L1420; decide))
#print axioms c1420_2887_disprove

theorem c1420_3497_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1420 A op → L3497 A op) := by
  intro claim
  exact (by unfold L3497; decide : ¬ L3497 Bool m5) (claim Bool m5 (by unfold L1420; decide))
#print axioms c1420_3497_disprove

theorem c1420_1270_prove : (∀ (A : Type) (op : A → A → A), L1420 A op → L1270 A op) := by
  intro A op h w x y z
  exact (h w z x x y)
#print axioms c1420_1270_prove

theorem c1420_3790_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1420 A op → L3790 A op) := by
  intro claim
  exact (by unfold L3790; decide : ¬ L3790 Bool m5) (claim Bool m5 (by unfold L1420; decide))
#print axioms c1420_3790_disprove

theorem c1420_19_prove : (∀ (A : Type) (op : A → A → A), L1420 A op → L19 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v0 v0 v1 (op v0 v0) v0)))) (Eq.symm (h (op (op (op v0 v0) v0) v1) v0 v2 v0 v0)))
  exact (Eq.symm (derived1 y z x))
#print axioms c1420_19_prove

theorem c1420_245_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1420 A op → L245 A op) := by
  intro claim
  exact (by unfold L245; decide : ¬ L245 Bool m5) (claim Bool m5 (by unfold L1420; decide))
#print axioms c1420_245_disprove

theorem c1420_4302_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1420 A op → L4302 A op) := by
  intro claim
  exact (by unfold L4302; decide : ¬ L4302 Bool m5) (claim Bool m5 (by unfold L1420; decide))
#print axioms c1420_4302_disprove

theorem c1420_3900_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1420 A op → L3900 A op) := by
  intro claim
  exact (by unfold L3900; decide : ¬ L3900 Bool m5) (claim Bool m5 (by unfold L1420; decide))
#print axioms c1420_3900_disprove

theorem c1420_2589_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1420 A op → L2589 A op) := by
  intro claim
  exact (by unfold L2589; decide : ¬ L2589 Bool m5) (claim Bool m5 (by unfold L1420; decide))
#print axioms c1420_2589_disprove

theorem c1420_3629_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1420 A op → L3629 A op) := by
  intro claim
  exact (by unfold L3629; decide : ¬ L3629 Bool m5) (claim Bool m5 (by unfold L1420; decide))
#print axioms c1420_3629_disprove
