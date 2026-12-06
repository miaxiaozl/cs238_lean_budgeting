import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L304 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) z)
def L1140 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op z z)) w))
def L1227 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op x x) y) z))
def L1317 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y x) y) z))
def L1508 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op z z)))
def L1610 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op y z)))
def L3498 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op z y) w))
def L3528 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op z x) x))
def L4601 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op x z) x)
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

theorem c4601_304_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4601 A op → L304 A op) := by
  intro claim
  exact (by unfold L304; decide : ¬ L304 Bool m0) (claim Bool m0 (by unfold L4601; decide))
#print axioms c4601_304_disprove

theorem c4601_1317_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4601 A op → L1317 A op) := by
  intro claim
  exact (by unfold L1317; decide : ¬ L1317 Bool m0) (claim Bool m0 (by unfold L4601; decide))
#print axioms c4601_1317_disprove

theorem c4601_1140_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4601 A op → L1140 A op) := by
  intro claim
  exact (by unfold L1140; decide : ¬ L1140 Bool m0) (claim Bool m0 (by unfold L4601; decide))
#print axioms c4601_1140_disprove

theorem c4601_1610_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4601 A op → L1610 A op) := by
  intro claim
  exact (by unfold L1610; decide : ¬ L1610 Bool m0) (claim Bool m0 (by unfold L4601; decide))
#print axioms c4601_1610_disprove

theorem c4601_1508_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4601 A op → L1508 A op) := by
  intro claim
  exact (by unfold L1508; decide : ¬ L1508 Bool m0) (claim Bool m0 (by unfold L4601; decide))
#print axioms c4601_1508_disprove

theorem c4601_3498_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4601 A op → L3498 A op) := by
  intro claim
  exact (by unfold L3498; decide : ¬ L3498 Bool m3) (claim Bool m3 (by unfold L4601; decide))
#print axioms c4601_3498_disprove

theorem c4601_1227_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4601 A op → L1227 A op) := by
  intro claim
  exact (by unfold L1227; decide : ¬ L1227 Bool m0) (claim Bool m0 (by unfold L4601; decide))
#print axioms c4601_1227_disprove

theorem c4601_3528_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4601 A op → L3528 A op) := by
  intro claim
  exact (by unfold L3528; decide : ¬ L3528 Bool m4) (claim Bool m4 (by unfold L4601; decide))
#print axioms c4601_3528_disprove
