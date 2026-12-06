import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L618 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op (op x y) z)))
def L1362 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z x) w) y))
def L1413 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) z) w))
def L1550 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op z (op w w)))
def L1988 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) (op w y))
def L3335 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op z z)))
def L3684 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y y) (op x x))
def L3865 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x (op x y)) y)
def L4409 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op (op y y) y)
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

theorem c3865_1362_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3865 A op → L1362 A op) := by
  intro claim
  exact (by unfold L1362; decide : ¬ L1362 Bool m0) (claim Bool m0 (by unfold L3865; decide))
#print axioms c3865_1362_disprove

theorem c3865_3335_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3865 A op → L3335 A op) := by
  intro claim
  exact (by unfold L3335; decide : ¬ L3335 Bool m4) (claim Bool m4 (by unfold L3865; decide))
#print axioms c3865_3335_disprove

theorem c3865_4409_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3865 A op → L4409 A op) := by
  intro claim
  exact (by unfold L4409; decide : ¬ L4409 Bool m4) (claim Bool m4 (by unfold L3865; decide))
#print axioms c3865_4409_disprove

theorem c3865_1988_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3865 A op → L1988 A op) := by
  intro claim
  exact (by unfold L1988; decide : ¬ L1988 Bool m0) (claim Bool m0 (by unfold L3865; decide))
#print axioms c3865_1988_disprove

theorem c3865_1550_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3865 A op → L1550 A op) := by
  intro claim
  exact (by unfold L1550; decide : ¬ L1550 Bool m0) (claim Bool m0 (by unfold L3865; decide))
#print axioms c3865_1550_disprove

theorem c3865_3684_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3865 A op → L3684 A op) := by
  intro claim
  exact (by unfold L3684; decide : ¬ L3684 Bool m12) (claim Bool m12 (by unfold L3865; decide))
#print axioms c3865_3684_disprove

theorem c3865_618_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3865 A op → L618 A op) := by
  intro claim
  exact (by unfold L618; decide : ¬ L618 Bool m0) (claim Bool m0 (by unfold L3865; decide))
#print axioms c3865_618_disprove

theorem c3865_1413_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3865 A op → L1413 A op) := by
  intro claim
  exact (by unfold L1413; decide : ¬ L1413 Bool m0) (claim Bool m0 (by unfold L3865; decide))
#print axioms c3865_1413_disprove
