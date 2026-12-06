import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L40 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y y)
def L184 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z z))
def L310 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y y))
def L915 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y x) (op z w)))
def L2111 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) (op y x))
def L2679 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z x)) x)
def L3274 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x (op z x)))
def L3277 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op x (op z w)))
def L3678 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y x) (op y y))
def L4057 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w w)) w)
def L4125 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x x) z) z)
def L4557 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w x) x)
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

theorem c3678_184_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3678 A op → L184 A op) := by
  intro claim
  exact (by unfold L184; decide : ¬ L184 Bool m0) (claim Bool m0 (by unfold L3678; decide))
#print axioms c3678_184_disprove

theorem c3678_915_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3678 A op → L915 A op) := by
  intro claim
  exact (by unfold L915; decide : ¬ L915 Bool m0) (claim Bool m0 (by unfold L3678; decide))
#print axioms c3678_915_disprove

theorem c3678_4057_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3678 A op → L4057 A op) := by
  intro claim
  exact (by unfold L4057; decide : ¬ L4057 Bool m2) (claim Bool m2 (by unfold L3678; decide))
#print axioms c3678_4057_disprove

theorem c3678_4125_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3678 A op → L4125 A op) := by
  intro claim
  exact (by unfold L4125; decide : ¬ L4125 Bool m2) (claim Bool m2 (by unfold L3678; decide))
#print axioms c3678_4125_disprove

theorem c3678_2111_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3678 A op → L2111 A op) := by
  intro claim
  exact (by unfold L2111; decide : ¬ L2111 Bool m0) (claim Bool m0 (by unfold L3678; decide))
#print axioms c3678_2111_disprove

theorem c3678_2679_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3678 A op → L2679 A op) := by
  intro claim
  exact (by unfold L2679; decide : ¬ L2679 Bool m0) (claim Bool m0 (by unfold L3678; decide))
#print axioms c3678_2679_disprove

theorem c3678_3277_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3678 A op → L3277 A op) := by
  intro claim
  exact (by unfold L3277; decide : ¬ L3277 Bool m2) (claim Bool m2 (by unfold L3678; decide))
#print axioms c3678_3277_disprove

theorem c3678_4557_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3678 A op → L4557 A op) := by
  intro claim
  exact (by unfold L4557; decide : ¬ L4557 Bool m2) (claim Bool m2 (by unfold L3678; decide))
#print axioms c3678_4557_disprove
