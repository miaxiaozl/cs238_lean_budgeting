import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L436 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op y (op x x))))
def L442 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op y (op z x))))
def L817 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op (op x x) (op x x)))
def L828 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) (op z x)))
def L835 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) (op y x)))
def L1115 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op x z)) x))
def L1698 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op y z) y))
def L1744 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op z y) z))
def L1990 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) (op w w))
def L3580 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op (op z w) w))
def L3920 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op x z)) x)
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

theorem c835_817_prove : (∀ (A : Type) (op : A → A → A), L835 A op → L817 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c835_817_prove

theorem c835_1115_disprove : ¬ (∀ (A : Type) (op : A → A → A), L835 A op → L1115 A op) := by
  intro claim
  exact (by unfold L1115; decide : ¬ L1115 Bool m4) (claim Bool m4 (by unfold L835; decide))
#print axioms c835_1115_disprove

theorem c835_1990_disprove : ¬ (∀ (A : Type) (op : A → A → A), L835 A op → L1990 A op) := by
  intro claim
  exact (by unfold L1990; decide : ¬ L1990 Bool m4) (claim Bool m4 (by unfold L835; decide))
#print axioms c835_1990_disprove

theorem c835_1744_disprove : ¬ (∀ (A : Type) (op : A → A → A), L835 A op → L1744 A op) := by
  intro claim
  exact (by unfold L1744; decide : ¬ L1744 Bool m4) (claim Bool m4 (by unfold L835; decide))
#print axioms c835_1744_disprove

theorem c835_1698_disprove : ¬ (∀ (A : Type) (op : A → A → A), L835 A op → L1698 A op) := by
  intro claim
  exact (by unfold L1698; decide : ¬ L1698 Bool m4) (claim Bool m4 (by unfold L835; decide))
#print axioms c835_1698_disprove

theorem c835_442_disprove : ¬ (∀ (A : Type) (op : A → A → A), L835 A op → L442 A op) := by
  intro claim
  exact (by unfold L442; decide : ¬ L442 Bool m6) (claim Bool m6 (by unfold L835; decide))
#print axioms c835_442_disprove

theorem c835_828_disprove : ¬ (∀ (A : Type) (op : A → A → A), L835 A op → L828 A op) := by
  intro claim
  exact (by unfold L828; decide : ¬ L828 Bool m4) (claim Bool m4 (by unfold L835; decide))
#print axioms c835_828_disprove

theorem c835_3580_disprove : ¬ (∀ (A : Type) (op : A → A → A), L835 A op → L3580 A op) := by
  intro claim
  exact (by unfold L3580; decide : ¬ L3580 Bool m4) (claim Bool m4 (by unfold L835; decide))
#print axioms c835_3580_disprove

theorem c835_3920_disprove : ¬ (∀ (A : Type) (op : A → A → A), L835 A op → L3920 A op) := by
  intro claim
  exact (by unfold L3920; decide : ¬ L3920 Bool m4) (claim Bool m4 (by unfold L835; decide))
#print axioms c835_3920_disprove
