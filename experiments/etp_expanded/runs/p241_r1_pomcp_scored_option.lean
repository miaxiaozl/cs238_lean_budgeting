import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L134 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) x))
def L173 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z y))
def L373 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) w)
def L389 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) z)
def L402 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) x)
def L614 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op x (op (op x x) x)))
def L978 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) (op x y)))
def L1461 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z (op x x)))
def L1601 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op z (op w w)))
def L2252 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op x (op y z))) w)
def L4609 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op y y) z)
def L4668 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) y) = (op (op z w) x)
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

theorem c4668_2252_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4668 A op → L2252 A op) := by
  intro claim
  exact (by unfold L2252; decide : ¬ L2252 Bool m0) (claim Bool m0 (by unfold L4668; decide))
#print axioms c4668_2252_disprove

theorem c4668_4609_prove : (∀ (A : Type) (op : A → A → A), L4668 A op → L4609 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v4))) (h v3 v4 v0 v2))
  have derived9 : ∀ v0 v1 v2 v3 v4 v5 : A, (op (op v0 v1) v2) = (op (op v3 v4) v5) := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (h v1 v2 v0 v0)) (derived2 v2 v0 v3 v4 v5))
  exact (derived9 x x y y y z)
#print axioms c4668_4609_prove

theorem c4668_134_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4668 A op → L134 A op) := by
  intro claim
  exact (by unfold L134; decide : ¬ L134 Bool m0) (claim Bool m0 (by unfold L4668; decide))
#print axioms c4668_134_disprove

theorem c373_4609_prove : (∀ (A : Type) (op : A → A → A), L373 A op → L4609 A op) := by
  intro A op h x y z
  have derived4 : ∀ v0 v1 v2 v3 v4 v5 : A, (op (op v0 v1) v2) = (op (op v3 v4) v5) := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (h v2 v0 v0 v1)) (h v5 v0 v3 v4))
  exact (derived4 x x y y y z)
#print axioms c373_4609_prove

theorem c4668_614_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4668 A op → L614 A op) := by
  intro claim
  exact (by unfold L614; decide : ¬ L614 Bool m0) (claim Bool m0 (by unfold L4668; decide))
#print axioms c4668_614_disprove

theorem c4668_1461_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4668 A op → L1461 A op) := by
  intro claim
  exact (by unfold L1461; decide : ¬ L1461 Bool m0) (claim Bool m0 (by unfold L4668; decide))
#print axioms c4668_1461_disprove

theorem c389_4609_prove : (∀ (A : Type) (op : A → A → A), L389 A op → L4609 A op) := by
  intro A op h x y z
  exact (h (op x x) y z)
#print axioms c389_4609_prove

theorem c402_4609_prove : (∀ (A : Type) (op : A → A → A), L402 A op → L4609 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op (op v2 v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op v2 v2) v0 v3))
  exact (derived5 (op x x) y y z)
#print axioms c402_4609_prove

theorem c4668_1601_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4668 A op → L1601 A op) := by
  intro claim
  exact (by unfold L1601; decide : ¬ L1601 Bool m0) (claim Bool m0 (by unfold L4668; decide))
#print axioms c4668_1601_disprove

theorem c4668_978_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4668 A op → L978 A op) := by
  intro claim
  exact (by unfold L978; decide : ¬ L978 Bool m0) (claim Bool m0 (by unfold L4668; decide))
#print axioms c4668_978_disprove

theorem c4668_173_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4668 A op → L173 A op) := by
  intro claim
  exact (by unfold L173; decide : ¬ L173 Bool m0) (claim Bool m0 (by unfold L4668; decide))
#print axioms c4668_173_disprove
