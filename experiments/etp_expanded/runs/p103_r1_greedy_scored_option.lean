import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L1 (A : Type) (op : A → A → A) := ∀ x : A, x = x
def L369 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y y) z)
def L815 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w u) u)))
def L1000 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op y y)))
def L1210 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w z)) w))
def L2374 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op x z))) z)
def L2694 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op z w)) w)
def L2930 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op x z)) z) w)
def L3056 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) y) x) y)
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

theorem c1_369_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1 A op → L369 A op) := by
  intro claim
  exact (by unfold L369; decide : ¬ L369 Bool m1) (claim Bool m1 (by unfold L1; decide))
#print axioms c1_369_disprove

theorem c1_2930_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1 A op → L2930 A op) := by
  intro claim
  exact (by unfold L2930; decide : ¬ L2930 Bool m0) (claim Bool m0 (by unfold L1; decide))
#print axioms c1_2930_disprove

theorem c1_3056_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1 A op → L3056 A op) := by
  intro claim
  exact (by unfold L3056; decide : ¬ L3056 Bool m0) (claim Bool m0 (by unfold L1; decide))
#print axioms c1_3056_disprove

theorem c1_1210_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1 A op → L1210 A op) := by
  intro claim
  exact (by unfold L1210; decide : ¬ L1210 Bool m0) (claim Bool m0 (by unfold L1; decide))
#print axioms c1_1210_disprove

theorem c1_2694_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1 A op → L2694 A op) := by
  intro claim
  exact (by unfold L2694; decide : ¬ L2694 Bool m0) (claim Bool m0 (by unfold L1; decide))
#print axioms c1_2694_disprove

theorem c1_2374_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1 A op → L2374 A op) := by
  intro claim
  exact (by unfold L2374; decide : ¬ L2374 Bool m0) (claim Bool m0 (by unfold L1; decide))
#print axioms c1_2374_disprove

theorem c1_1000_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1 A op → L1000 A op) := by
  intro claim
  exact (by unfold L1000; decide : ¬ L1000 Bool m0) (claim Bool m0 (by unfold L1; decide))
#print axioms c1_1000_disprove

theorem c1_815_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1 A op → L815 A op) := by
  intro claim
  exact (by unfold L815; decide : ¬ L815 Bool m0) (claim Bool m0 (by unfold L1; decide))
#print axioms c1_815_disprove
