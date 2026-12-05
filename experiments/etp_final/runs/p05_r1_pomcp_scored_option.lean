import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L403 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) y)
def L407 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) y)
def L1091 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op y z)) w))
def L1430 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op x (op y z)))
def L2895 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x (op y z)) w) y)
def L3802 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op x x))
def L3951 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op x x)) x)
def L4108 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y z) z) x)
def L4258 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) w) y)
def L4495 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op z y) z)
def L4617 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) y) = (op (op z x) w)
def L4671 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) y) = (op (op z w) u)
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

theorem c4258_403_prove : (∀ (A : Type) (op : A → A → A), L4258 A op → L403 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  exact (derived1 x y (op z z))
#print axioms c4258_403_prove

theorem c4258_407_prove : (∀ (A : Type) (op : A → A → A), L4258 A op → L407 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  exact (derived1 x y (op z w))
#print axioms c4258_407_prove

theorem c4258_1430_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4258 A op → L1430 A op) := by
  intro claim
  exact (by unfold L1430; decide : ¬ L1430 Bool m0) (claim Bool m0 (by unfold L4258; decide))
#print axioms c4258_1430_disprove

theorem c4258_4108_prove : (∀ (A : Type) (op : A → A → A), L4258 A op → L4108 A op) := by
  intro A op h x y z
  exact (h z x x y)
#print axioms c4258_4108_prove

theorem c4258_4617_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4258 A op → L4617 A op) := by
  intro claim
  exact (by unfold L4617; decide : ¬ L4617 Bool m5) (claim Bool m5 (by unfold L4258; decide))
#print axioms c4258_4617_disprove

theorem c4258_3951_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4258 A op → L3951 A op) := by
  intro claim
  exact (by unfold L3951; decide : ¬ L3951 Bool m5) (claim Bool m5 (by unfold L4258; decide))
#print axioms c4258_3951_disprove

theorem c4258_1091_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4258 A op → L1091 A op) := by
  intro claim
  exact (by unfold L1091; decide : ¬ L1091 Bool m0) (claim Bool m0 (by unfold L4258; decide))
#print axioms c4258_1091_disprove

theorem c4258_2895_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4258 A op → L2895 A op) := by
  intro claim
  exact (by unfold L2895; decide : ¬ L2895 Bool m0) (claim Bool m0 (by unfold L4258; decide))
#print axioms c4258_2895_disprove

theorem c4258_4671_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4258 A op → L4671 A op) := by
  intro claim
  exact (by unfold L4671; decide : ¬ L4671 Bool m5) (claim Bool m5 (by unfold L4258; decide))
#print axioms c4258_4671_disprove

theorem c4258_4495_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4258 A op → L4495 A op) := by
  intro claim
  exact (by unfold L4495; decide : ¬ L4495 Bool m5) (claim Bool m5 (by unfold L4258; decide))
#print axioms c4258_4495_disprove

theorem c4258_3802_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4258 A op → L3802 A op) := by
  intro claim
  exact (by unfold L3802; decide : ¬ L3802 Bool m5) (claim Bool m5 (by unfold L4258; decide))
#print axioms c4258_3802_disprove
