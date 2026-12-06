import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L43 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y x)
def L1973 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z x)) (op w w))
def L2384 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op y x))) w)
def L3474 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op (op x y) x))
def L3476 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op x y) z))
def L3823 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) (op y x))
def L3951 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op x x)) x)
def L3953 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op x x)) z)
def L3983 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op z w)) x)
def L4083 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op y x) y) x)
def L4444 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op y x) z)
def L4684 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) z) = (op (op z y) x)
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

theorem c3823_3476_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3823 A op → L3476 A op) := by
  intro claim
  exact (by unfold L3476; decide : ¬ L3476 Bool m6) (claim Bool m6 (by unfold L3823; decide))
#print axioms c3823_3476_disprove

theorem c3823_1973_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3823 A op → L1973 A op) := by
  intro claim
  exact (by unfold L1973; decide : ¬ L1973 Bool m0) (claim Bool m0 (by unfold L3823; decide))
#print axioms c3823_1973_disprove

theorem c3823_3953_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3823 A op → L3953 A op) := by
  intro claim
  exact (by unfold L3953; decide : ¬ L3953 Bool m6) (claim Bool m6 (by unfold L3823; decide))
#print axioms c3823_3953_disprove

theorem c3823_2384_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3823 A op → L2384 A op) := by
  intro claim
  exact (by unfold L2384; decide : ¬ L2384 Bool m0) (claim Bool m0 (by unfold L3823; decide))
#print axioms c3823_2384_disprove

theorem c3823_3983_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3823 A op → L3983 A op) := by
  intro claim
  exact (by unfold L3983; decide : ¬ L3983 Bool m6) (claim Bool m6 (by unfold L3823; decide))
#print axioms c3823_3983_disprove

theorem c3823_4444_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3823 A op → L4444 A op) := by
  intro claim
  exact (by unfold L4444; decide : ¬ L4444 Bool m6) (claim Bool m6 (by unfold L3823; decide))
#print axioms c3823_4444_disprove
