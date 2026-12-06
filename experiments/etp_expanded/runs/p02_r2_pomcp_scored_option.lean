import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L23 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) x)
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L214 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) x)
def L726 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op z x) w)))
def L1127 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op y z)) z))
def L1426 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) (op x (op x x)))
def L1529 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op y (op y y)))
def L2271 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op y z))) z)
def L2298 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op x z))) z)
def L2462 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y x) z)) x)
def L3232 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) y) x)
def L4318 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op x (op z z))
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

theorem c2462_4318_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2462 A op → L4318 A op) := by
  intro claim
  exact (by unfold L4318; decide : ¬ L4318 Bool m10) (claim Bool m10 (by unfold L2462; decide))
#print axioms c2462_4318_disprove

theorem c2462_1529_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2462 A op → L1529 A op) := by
  intro claim
  exact (by unfold L1529; decide : ¬ L1529 Bool m2) (claim Bool m2 (by unfold L2462; decide))
#print axioms c2462_1529_disprove

theorem c2462_2298_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2462 A op → L2298 A op) := by
  intro claim
  exact (by unfold L2298; decide : ¬ L2298 Bool m2) (claim Bool m2 (by unfold L2462; decide))
#print axioms c2462_2298_disprove

theorem c2462_3232_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2462 A op → L3232 A op) := by
  intro claim
  exact (by unfold L3232; decide : ¬ L3232 Bool m2) (claim Bool m2 (by unfold L2462; decide))
#print axioms c2462_3232_disprove

theorem c2462_1426_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2462 A op → L1426 A op) := by
  intro claim
  exact (by unfold L1426; decide : ¬ L1426 Bool m2) (claim Bool m2 (by unfold L2462; decide))
#print axioms c2462_1426_disprove

theorem c2462_1127_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2462 A op → L1127 A op) := by
  intro claim
  exact (by unfold L1127; decide : ¬ L1127 Bool m2) (claim Bool m2 (by unfold L2462; decide))
#print axioms c2462_1127_disprove

theorem c2462_726_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2462 A op → L726 A op) := by
  intro claim
  exact (by unfold L726; decide : ¬ L726 Bool m2) (claim Bool m2 (by unfold L2462; decide))
#print axioms c2462_726_disprove

theorem c2462_2271_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2462 A op → L2271 A op) := by
  intro claim
  exact (by unfold L2271; decide : ¬ L2271 Bool m2) (claim Bool m2 (by unfold L2462; decide))
#print axioms c2462_2271_disprove
