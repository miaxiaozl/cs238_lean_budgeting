import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L222 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x y)) y)
def L658 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op z z) y)))
def L2222 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op z x))
def L2248 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x (op y y))) z)
def L2797 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y z)) z)
def L3052 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) x) y) x)
def L3055 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) y) x) x)
def L3061 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x x) y) z) x)
def L3529 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op z x) y))
def L4378 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op w (op u z))
def L4446 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op (op y y) y)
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

theorem c3061_3055_prove : (∀ (A : Type) (op : A → A → A), L3061 A op → L3055 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3061_3055_prove

theorem c3061_3052_prove : (∀ (A : Type) (op : A → A → A), L3061 A op → L3052 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3061_3052_prove

theorem c3061_658_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3061 A op → L658 A op) := by
  intro claim
  exact (by unfold L658; decide : ¬ L658 Bool m3) (claim Bool m3 (by unfold L3061; decide))
#print axioms c3061_658_disprove

theorem c3061_222_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3061 A op → L222 A op) := by
  intro claim
  exact (by unfold L222; decide : ¬ L222 Bool m3) (claim Bool m3 (by unfold L3061; decide))
#print axioms c3061_222_disprove

theorem c3061_4378_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3061 A op → L4378 A op) := by
  intro claim
  exact (by unfold L4378; decide : ¬ L4378 Bool m3) (claim Bool m3 (by unfold L3061; decide))
#print axioms c3061_4378_disprove

theorem c3061_2222_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3061 A op → L2222 A op) := by
  intro claim
  exact (by unfold L2222; decide : ¬ L2222 Bool m3) (claim Bool m3 (by unfold L3061; decide))
#print axioms c3061_2222_disprove

theorem c3061_2248_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3061 A op → L2248 A op) := by
  intro claim
  exact (by unfold L2248; decide : ¬ L2248 Bool m10) (claim Bool m10 (by unfold L3061; decide))
#print axioms c3061_2248_disprove

theorem c3061_2797_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3061 A op → L2797 A op) := by
  intro claim
  exact (by unfold L2797; decide : ¬ L2797 Bool m3) (claim Bool m3 (by unfold L3061; decide))
#print axioms c3061_2797_disprove

theorem c3061_4446_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3061 A op → L4446 A op) := by
  intro claim
  exact (by unfold L4446; decide : ¬ L4446 Bool m3) (claim Bool m3 (by unfold L3061; decide))
#print axioms c3061_4446_disprove
