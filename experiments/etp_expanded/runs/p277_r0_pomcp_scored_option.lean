import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L86 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y x)))
def L142 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) x))
def L170 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op y y))
def L240 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) z)
def L252 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) z)
def L296 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) z)
def L761 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y y) x)))
def L1130 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op z x)) y))
def L2125 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) x) (op x y))
def L2520 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x z) y)) w)
def L3971 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z x)) x)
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

theorem c761_86_prove : (∀ (A : Type) (op : A → A → A), L761 A op → L86 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v2 v2) v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 (op v0 v0))))) (Eq.symm (h (op (op v2 v2) v1) v0 v2)))
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 hole))) (Eq.symm (derived1 v2 v3 v0)))) (Eq.symm (h v3 v0 v1)))
  exact (Eq.symm (derived3 y z y x))
#print axioms c761_86_prove

theorem c761_2520_disprove : ¬ (∀ (A : Type) (op : A → A → A), L761 A op → L2520 A op) := by
  intro claim
  exact (by unfold L2520; decide : ¬ L2520 Bool m10) (claim Bool m10 (by unfold L761; decide))
#print axioms c761_2520_disprove

theorem c761_2125_disprove : ¬ (∀ (A : Type) (op : A → A → A), L761 A op → L2125 A op) := by
  intro claim
  exact (by unfold L2125; decide : ¬ L2125 Bool m10) (claim Bool m10 (by unfold L761; decide))
#print axioms c761_2125_disprove

theorem c761_240_disprove : ¬ (∀ (A : Type) (op : A → A → A), L761 A op → L240 A op) := by
  intro claim
  exact (by unfold L240; decide : ¬ L240 Bool m10) (claim Bool m10 (by unfold L761; decide))
#print axioms c761_240_disprove

theorem c761_170_disprove : ¬ (∀ (A : Type) (op : A → A → A), L761 A op → L170 A op) := by
  intro claim
  exact (by unfold L170; decide : ¬ L170 Bool m10) (claim Bool m10 (by unfold L761; decide))
#print axioms c761_170_disprove

theorem c761_296_disprove : ¬ (∀ (A : Type) (op : A → A → A), L761 A op → L296 A op) := by
  intro claim
  exact (by unfold L296; decide : ¬ L296 Bool m10) (claim Bool m10 (by unfold L761; decide))
#print axioms c761_296_disprove

theorem c761_3971_disprove : ¬ (∀ (A : Type) (op : A → A → A), L761 A op → L3971 A op) := by
  intro claim
  exact (by unfold L3971; decide : ¬ L3971 Bool m10) (claim Bool m10 (by unfold L761; decide))
#print axioms c761_3971_disprove

theorem c761_1130_disprove : ¬ (∀ (A : Type) (op : A → A → A), L761 A op → L1130 A op) := by
  intro claim
  exact (by unfold L1130; decide : ¬ L1130 Bool m10) (claim Bool m10 (by unfold L761; decide))
#print axioms c761_1130_disprove

theorem c761_252_disprove : ¬ (∀ (A : Type) (op : A → A → A), L761 A op → L252 A op) := by
  intro claim
  exact (by unfold L252; decide : ¬ L252 Bool m10) (claim Bool m10 (by unfold L761; decide))
#print axioms c761_252_disprove
