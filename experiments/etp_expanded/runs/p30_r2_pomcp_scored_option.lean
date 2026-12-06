import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L31 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) x)
def L1621 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op w w)))
def L1682 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op (op x x) y))
def L2260 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op x z))) y)
def L2886 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) y) x)
def L3011 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) y) x)
def L4359 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op x (op z w))
def L4397 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op x x) z)
def L4592 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) x) = (op (op y y) z)
def L4596 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) x) = (op (op y z) w)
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

theorem c3011_4397_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3011 A op → L4397 A op) := by
  intro claim
  exact (by unfold L4397; decide : ¬ L4397 Bool m6) (claim Bool m6 (by unfold L3011; decide))
#print axioms c3011_4397_disprove

theorem c3011_1682_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3011 A op → L1682 A op) := by
  intro claim
  exact (by unfold L1682; decide : ¬ L1682 Bool m10) (claim Bool m10 (by unfold L3011; decide))
#print axioms c3011_1682_disprove

theorem c3011_31_prove : (∀ (A : Type) (op : A → A → A), L3011 A op → L31 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op (op v0 v0) (op v1 v1)) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op (op v0 v0) (op v1 v1)) (op v0 v0) v1)))) (Eq.symm (h v2 (op (op v0 v0) (op v1 v1)) v0)))
  have derived4 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (derived1 v0 v0 (op v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived4 y x))
#print axioms c3011_31_prove

theorem c3011_2886_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3011 A op → L2886 A op) := by
  intro claim
  exact (by unfold L2886; decide : ¬ L2886 Bool m6) (claim Bool m6 (by unfold L3011; decide))
#print axioms c3011_2886_disprove

theorem c3011_4596_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3011 A op → L4596 A op) := by
  intro claim
  exact (by unfold L4596; decide : ¬ L4596 Bool m6) (claim Bool m6 (by unfold L3011; decide))
#print axioms c3011_4596_disprove

theorem c3011_1621_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3011 A op → L1621 A op) := by
  intro claim
  exact (by unfold L1621; decide : ¬ L1621 Bool m6) (claim Bool m6 (by unfold L3011; decide))
#print axioms c3011_1621_disprove

theorem c3011_4359_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3011 A op → L4359 A op) := by
  intro claim
  exact (by unfold L4359; decide : ¬ L4359 Bool m6) (claim Bool m6 (by unfold L3011; decide))
#print axioms c3011_4359_disprove

theorem c3011_2260_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3011 A op → L2260 A op) := by
  intro claim
  exact (by unfold L2260; decide : ¬ L2260 Bool m6) (claim Bool m6 (by unfold L3011; decide))
#print axioms c3011_2260_disprove

theorem c3011_4592_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3011 A op → L4592 A op) := by
  intro claim
  exact (by unfold L4592; decide : ¬ L4592 Bool m6) (claim Bool m6 (by unfold L3011; decide))
#print axioms c3011_4592_disprove
