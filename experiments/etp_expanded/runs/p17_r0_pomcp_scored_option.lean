import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L8 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op x x))
def L151 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) (op x x))
def L469 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op x (op z x))))
def L1039 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op x y)) y))
def L1043 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op x z)) z))
def L1139 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op z z)) z))
def L1244 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y x) z) x))
def L1361 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z x) w) x))
def L1593 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op z (op y w)))
def L1752 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z w) z))
def L2193 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) y) (op w w))
def L3803 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op x y))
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

theorem c1043_1039_prove : (∀ (A : Type) (op : A → A → A), L1043 A op → L1039 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c1043_1039_prove

theorem c1043_469_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1043 A op → L469 A op) := by
  intro claim
  exact (by unfold L469; decide : ¬ L469 Bool m4) (claim Bool m4 (by unfold L1043; decide))
#print axioms c1043_469_disprove

theorem c1043_1361_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1043 A op → L1361 A op) := by
  intro claim
  exact (by unfold L1361; decide : ¬ L1361 Bool m4) (claim Bool m4 (by unfold L1043; decide))
#print axioms c1043_1361_disprove

theorem c1043_1139_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1043 A op → L1139 A op) := by
  intro claim
  exact (by unfold L1139; decide : ¬ L1139 Bool m4) (claim Bool m4 (by unfold L1043; decide))
#print axioms c1043_1139_disprove

theorem c1043_2193_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1043 A op → L2193 A op) := by
  intro claim
  exact (by unfold L2193; decide : ¬ L2193 Bool m4) (claim Bool m4 (by unfold L1043; decide))
#print axioms c1043_2193_disprove

theorem c1043_151_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1043 A op → L151 A op) := by
  intro claim
  exact (by unfold L151; decide : ¬ L151 Bool m4) (claim Bool m4 (by unfold L1043; decide))
#print axioms c1043_151_disprove

theorem c1043_3803_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1043 A op → L3803 A op) := by
  intro claim
  exact (by unfold L3803; decide : ¬ L3803 Bool m4) (claim Bool m4 (by unfold L1043; decide))
#print axioms c1043_3803_disprove

theorem c1043_1752_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1043 A op → L1752 A op) := by
  intro claim
  exact (by unfold L1752; decide : ¬ L1752 Bool m4) (claim Bool m4 (by unfold L1043; decide))
#print axioms c1043_1752_disprove

theorem c1043_1593_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1043 A op → L1593 A op) := by
  intro claim
  exact (by unfold L1593; decide : ¬ L1593 Bool m4) (claim Bool m4 (by unfold L1043; decide))
#print axioms c1043_1593_disprove
