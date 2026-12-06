import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L208 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) x)
def L806 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w w) x)))
def L980 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z z) (op x w)))
def L1138 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op z z)) y))
def L1173 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y z)) z))
def L1970 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z x)) (op w x))
def L3028 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z w)) x) u)
def L3868 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x (op y x)) y)
def L4591 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) x) = (op (op y y) y)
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

theorem c3868_1970_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3868 A op → L1970 A op) := by
  intro claim
  exact (by unfold L1970; decide : ¬ L1970 Bool m0) (claim Bool m0 (by unfold L3868; decide))
#print axioms c3868_1970_disprove

theorem c3868_208_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3868 A op → L208 A op) := by
  intro claim
  exact (by unfold L208; decide : ¬ L208 Bool m0) (claim Bool m0 (by unfold L3868; decide))
#print axioms c3868_208_disprove

theorem c3868_4591_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3868 A op → L4591 A op) := by
  intro claim
  exact (by unfold L4591; decide : ¬ L4591 Bool m6) (claim Bool m6 (by unfold L3868; decide))
#print axioms c3868_4591_disprove

theorem c3868_1138_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3868 A op → L1138 A op) := by
  intro claim
  exact (by unfold L1138; decide : ¬ L1138 Bool m0) (claim Bool m0 (by unfold L3868; decide))
#print axioms c3868_1138_disprove

theorem c3868_1173_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3868 A op → L1173 A op) := by
  intro claim
  exact (by unfold L1173; decide : ¬ L1173 Bool m0) (claim Bool m0 (by unfold L3868; decide))
#print axioms c3868_1173_disprove

theorem c3868_806_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3868 A op → L806 A op) := by
  intro claim
  exact (by unfold L806; decide : ¬ L806 Bool m0) (claim Bool m0 (by unfold L3868; decide))
#print axioms c3868_806_disprove

theorem c3868_3028_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3868 A op → L3028 A op) := by
  intro claim
  exact (by unfold L3028; decide : ¬ L3028 Bool m0) (claim Bool m0 (by unfold L3868; decide))
#print axioms c3868_3028_disprove

theorem c3868_980_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3868 A op → L980 A op) := by
  intro claim
  exact (by unfold L980; decide : ¬ L980 Bool m0) (claim Bool m0 (by unfold L3868; decide))
#print axioms c3868_980_disprove
