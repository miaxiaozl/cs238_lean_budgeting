import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L123 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x z) w))
def L214 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) x)
def L482 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op y (op z w))))
def L935 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) (op z y)))
def L1064 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op z z)) y))
def L1094 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op z x)) z))
def L1129 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op z x)) x))
def L2466 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y y) x)) x)
def L2472 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y y) z)) x)
def L3038 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z w)) z) u)
def L3937 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op z x)) w)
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

theorem c2472_2466_prove : (∀ (A : Type) (op : A → A → A), L2472 A op → L2466 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c2472_2466_prove

theorem c2472_1064_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2472 A op → L1064 A op) := by
  intro claim
  exact (by unfold L1064; decide : ¬ L1064 Bool m2) (claim Bool m2 (by unfold L2472; decide))
#print axioms c2472_1064_disprove

theorem c2472_3937_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2472 A op → L3937 A op) := by
  intro claim
  exact (by unfold L3937; decide : ¬ L3937 Bool m2) (claim Bool m2 (by unfold L2472; decide))
#print axioms c2472_3937_disprove

theorem c2472_935_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2472 A op → L935 A op) := by
  intro claim
  exact (by unfold L935; decide : ¬ L935 Bool m2) (claim Bool m2 (by unfold L2472; decide))
#print axioms c2472_935_disprove

theorem c2472_1094_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2472 A op → L1094 A op) := by
  intro claim
  exact (by unfold L1094; decide : ¬ L1094 Bool m2) (claim Bool m2 (by unfold L2472; decide))
#print axioms c2472_1094_disprove

theorem c2472_1129_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2472 A op → L1129 A op) := by
  intro claim
  exact (by unfold L1129; decide : ¬ L1129 Bool m2) (claim Bool m2 (by unfold L2472; decide))
#print axioms c2472_1129_disprove

theorem c2472_3038_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2472 A op → L3038 A op) := by
  intro claim
  exact (by unfold L3038; decide : ¬ L3038 Bool m2) (claim Bool m2 (by unfold L2472; decide))
#print axioms c2472_3038_disprove

theorem c2472_482_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2472 A op → L482 A op) := by
  intro claim
  exact (by unfold L482; decide : ¬ L482 Bool m2) (claim Bool m2 (by unfold L2472; decide))
#print axioms c2472_482_disprove

theorem c2472_123_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2472 A op → L123 A op) := by
  intro claim
  exact (by unfold L123; decide : ¬ L123 Bool m2) (claim Bool m2 (by unfold L2472; decide))
#print axioms c2472_123_disprove
