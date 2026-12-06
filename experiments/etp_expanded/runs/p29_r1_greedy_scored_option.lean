import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L214 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) x)
def L548 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op x (op z w))))
def L1638 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op (op y y) y))
def L1948 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y z)) (op y w))
def L2484 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y z) z)) x)
def L2607 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) y)) z)
def L2771 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x x)) y)
def L3138 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y x) z) w) u)
def L3174 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) z) w) w)
def L3493 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op z x) z))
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

theorem c2484_3174_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2484 A op → L3174 A op) := by
  intro claim
  exact (by unfold L3174; decide : ¬ L3174 Bool m2) (claim Bool m2 (by unfold L2484; decide))
#print axioms c2484_3174_disprove

theorem c2484_1948_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2484 A op → L1948 A op) := by
  intro claim
  exact (by unfold L1948; decide : ¬ L1948 Bool m2) (claim Bool m2 (by unfold L2484; decide))
#print axioms c2484_1948_disprove

theorem c2484_548_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2484 A op → L548 A op) := by
  intro claim
  exact (by unfold L548; decide : ¬ L548 Bool m2) (claim Bool m2 (by unfold L2484; decide))
#print axioms c2484_548_disprove

theorem c2484_3138_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2484 A op → L3138 A op) := by
  intro claim
  exact (by unfold L3138; decide : ¬ L3138 Bool m2) (claim Bool m2 (by unfold L2484; decide))
#print axioms c2484_3138_disprove

theorem c2484_2607_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2484 A op → L2607 A op) := by
  intro claim
  exact (by unfold L2607; decide : ¬ L2607 Bool m2) (claim Bool m2 (by unfold L2484; decide))
#print axioms c2484_2607_disprove

theorem c2484_1638_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2484 A op → L1638 A op) := by
  intro claim
  exact (by unfold L1638; decide : ¬ L1638 Bool m2) (claim Bool m2 (by unfold L2484; decide))
#print axioms c2484_1638_disprove

theorem c2484_3493_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2484 A op → L3493 A op) := by
  intro claim
  exact (by unfold L3493; decide : ¬ L3493 Bool m2) (claim Bool m2 (by unfold L2484; decide))
#print axioms c2484_3493_disprove

theorem c2484_2771_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2484 A op → L2771 A op) := by
  intro claim
  exact (by unfold L2771; decide : ¬ L2771 Bool m2) (claim Bool m2 (by unfold L2484; decide))
#print axioms c2484_2771_disprove
