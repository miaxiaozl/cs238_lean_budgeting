import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L38 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x y)
def L310 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y y))
def L362 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) y)
def L1704 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z x) w))
def L1861 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) (op y y))
def L2311 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op z x))) y)
def L2572 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) y)) y)
def L2758 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op z y)) y)
def L3370 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op z x)))
def L3844 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op y w))
def L3871 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x (op y y)) y)
def L4343 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op y (op x x))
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

theorem c3871_4343_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3871 A op → L4343 A op) := by
  intro claim
  exact (by unfold L4343; decide : ¬ L4343 Bool m12) (claim Bool m12 (by unfold L3871; decide))
#print axioms c3871_4343_disprove

theorem c3871_2311_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3871 A op → L2311 A op) := by
  intro claim
  exact (by unfold L2311; decide : ¬ L2311 Bool m0) (claim Bool m0 (by unfold L3871; decide))
#print axioms c3871_2311_disprove

theorem c3871_2572_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3871 A op → L2572 A op) := by
  intro claim
  exact (by unfold L2572; decide : ¬ L2572 Bool m0) (claim Bool m0 (by unfold L3871; decide))
#print axioms c3871_2572_disprove

theorem c3871_3844_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3871 A op → L3844 A op) := by
  intro claim
  exact (by unfold L3844; decide : ¬ L3844 Bool m12) (claim Bool m12 (by unfold L3871; decide))
#print axioms c3871_3844_disprove

theorem c3871_3370_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3871 A op → L3370 A op) := by
  intro claim
  exact (by unfold L3370; decide : ¬ L3370 Bool m12) (claim Bool m12 (by unfold L3871; decide))
#print axioms c3871_3370_disprove

theorem c3871_2758_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3871 A op → L2758 A op) := by
  intro claim
  exact (by unfold L2758; decide : ¬ L2758 Bool m0) (claim Bool m0 (by unfold L3871; decide))
#print axioms c3871_2758_disprove

theorem c3871_1861_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3871 A op → L1861 A op) := by
  intro claim
  exact (by unfold L1861; decide : ¬ L1861 Bool m0) (claim Bool m0 (by unfold L3871; decide))
#print axioms c3871_1861_disprove

theorem c3871_1704_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3871 A op → L1704 A op) := by
  intro claim
  exact (by unfold L1704; decide : ¬ L1704 Bool m0) (claim Bool m0 (by unfold L3871; decide))
#print axioms c3871_1704_disprove
