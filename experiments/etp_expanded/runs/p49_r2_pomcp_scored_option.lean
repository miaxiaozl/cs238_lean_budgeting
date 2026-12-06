import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L203 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x (op x x)) x)
def L314 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x z))
def L349 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y w))
def L384 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y x) x)
def L858 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op y z)))
def L1034 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op x (op y z)) w))
def L1798 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z z) y))
def L2020 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op z y))
def L2103 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) y) (op z x))
def L3076 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x y) y) x) y)
def L4154 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op y x) x) x)
def L4563 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w y) y)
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

theorem c4563_203_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4563 A op → L203 A op) := by
  intro claim
  exact (by unfold L203; decide : ¬ L203 Bool m0) (claim Bool m0 (by unfold L4563; decide))
#print axioms c4563_203_disprove

theorem c4563_2103_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4563 A op → L2103 A op) := by
  intro claim
  exact (by unfold L2103; decide : ¬ L2103 Bool m0) (claim Bool m0 (by unfold L4563; decide))
#print axioms c4563_2103_disprove

theorem c4563_858_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4563 A op → L858 A op) := by
  intro claim
  exact (by unfold L858; decide : ¬ L858 Bool m0) (claim Bool m0 (by unfold L4563; decide))
#print axioms c4563_858_disprove

theorem c4563_1798_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4563 A op → L1798 A op) := by
  intro claim
  exact (by unfold L1798; decide : ¬ L1798 Bool m0) (claim Bool m0 (by unfold L4563; decide))
#print axioms c4563_1798_disprove

theorem c4563_2020_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4563 A op → L2020 A op) := by
  intro claim
  exact (by unfold L2020; decide : ¬ L2020 Bool m0) (claim Bool m0 (by unfold L4563; decide))
#print axioms c4563_2020_disprove
