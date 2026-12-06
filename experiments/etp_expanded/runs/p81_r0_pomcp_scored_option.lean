import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L1896 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x y)) (op x z))
def L2097 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) y) (op x x))
def L2143 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) y) (op z w))
def L2531 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op y x) x)) y)
def L3253 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x (op x x)))
def L3296 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z (op z x)))
def L3305 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op x (op x x)))
def L3988 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op x x)) x)
def L4149 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op x z) w) x)
def L4283 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op x (op y x))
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

theorem c4283_2531_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4283 A op → L2531 A op) := by
  intro claim
  exact (by unfold L2531; decide : ¬ L2531 Bool m0) (claim Bool m0 (by unfold L4283; decide))
#print axioms c4283_2531_disprove

theorem c4283_2143_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4283 A op → L2143 A op) := by
  intro claim
  exact (by unfold L2143; decide : ¬ L2143 Bool m0) (claim Bool m0 (by unfold L4283; decide))
#print axioms c4283_2143_disprove

theorem c4283_4149_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4283 A op → L4149 A op) := by
  intro claim
  exact (by unfold L4149; decide : ¬ L4149 Bool m1) (claim Bool m1 (by unfold L4283; decide))
#print axioms c4283_4149_disprove

theorem c4283_2097_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4283 A op → L2097 A op) := by
  intro claim
  exact (by unfold L2097; decide : ¬ L2097 Bool m0) (claim Bool m0 (by unfold L4283; decide))
#print axioms c4283_2097_disprove

theorem c4283_1896_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4283 A op → L1896 A op) := by
  intro claim
  exact (by unfold L1896; decide : ¬ L1896 Bool m0) (claim Bool m0 (by unfold L4283; decide))
#print axioms c4283_1896_disprove

theorem c4283_3296_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4283 A op → L3296 A op) := by
  intro claim
  exact (by unfold L3296; decide : ¬ L3296 Bool m1) (claim Bool m1 (by unfold L4283; decide))
#print axioms c4283_3296_disprove

theorem c4283_3988_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4283 A op → L3988 A op) := by
  intro claim
  exact (by unfold L3988; decide : ¬ L3988 Bool m1) (claim Bool m1 (by unfold L4283; decide))
#print axioms c4283_3988_disprove

theorem c4283_3305_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4283 A op → L3305 A op) := by
  intro claim
  exact (by unfold L3305; decide : ¬ L3305 Bool m1) (claim Bool m1 (by unfold L4283; decide))
#print axioms c4283_3305_disprove
