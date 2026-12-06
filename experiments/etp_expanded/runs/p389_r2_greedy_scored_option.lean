import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L300 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) z)
def L352 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z z))
def L372 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) z)
def L889 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op x x)))
def L1408 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) y) w))
def L2302 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op y x))) z)
def L2614 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z z) w)) y)
def L3506 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op z w) w))
def L3741 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op z z))
def L3895 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op y z)) z)
def L4501 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op z w) x)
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

theorem c3506_2302_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3506 A op → L2302 A op) := by
  intro claim
  exact (by unfold L2302; decide : ¬ L2302 Bool m0) (claim Bool m0 (by unfold L3506; decide))
#print axioms c3506_2302_disprove

theorem c3506_300_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3506 A op → L300 A op) := by
  intro claim
  exact (by unfold L300; decide : ¬ L300 Bool m0) (claim Bool m0 (by unfold L3506; decide))
#print axioms c3506_300_disprove

theorem c3506_2614_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3506 A op → L2614 A op) := by
  intro claim
  exact (by unfold L2614; decide : ¬ L2614 Bool m0) (claim Bool m0 (by unfold L3506; decide))
#print axioms c3506_2614_disprove

theorem c3506_889_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3506 A op → L889 A op) := by
  intro claim
  exact (by unfold L889; decide : ¬ L889 Bool m0) (claim Bool m0 (by unfold L3506; decide))
#print axioms c3506_889_disprove

theorem c3506_1408_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3506 A op → L1408 A op) := by
  intro claim
  exact (by unfold L1408; decide : ¬ L1408 Bool m0) (claim Bool m0 (by unfold L3506; decide))
#print axioms c3506_1408_disprove

theorem c352_3895_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3895 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x x (op y (op y z)) z)
#print axioms c352_3895_prove

theorem c41_3895_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3895 A op) := by
  intro A op h x y z
  exact (h x (op y (op y z)) z)
#print axioms c41_3895_prove

theorem c41_3741_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3741 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op x z) (op z z))
#print axioms c41_3741_prove

theorem c352_4501_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L4501 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x (op y y) (op z w) x)
#print axioms c352_4501_prove

theorem c352_3741_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3741 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y (op x z) (op z z))
#print axioms c352_3741_prove

theorem c41_4501_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4501 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y y) (op z w) x)
#print axioms c41_4501_prove
