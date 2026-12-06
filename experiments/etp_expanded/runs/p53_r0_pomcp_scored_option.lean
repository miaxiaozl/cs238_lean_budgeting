import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L414 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op x (op y y))))
def L912 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y x) (op z x)))
def L2378 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op x w))) z)
def L3016 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) z) y)
def L3436 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op y y)))
def L3810 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op z x))
def L3875 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x (op y z)) z)
def L4330 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op z (op y x))
def L4666 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op z y) y)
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

theorem c3810_4666_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3810 A op → L4666 A op) := by
  intro claim
  exact (by unfold L4666; decide : ¬ L4666 Bool m6) (claim Bool m6 (by unfold L3810; decide))
#print axioms c3810_4666_disprove

theorem c3810_4330_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3810 A op → L4330 A op) := by
  intro claim
  exact (by unfold L4330; decide : ¬ L4330 Bool m6) (claim Bool m6 (by unfold L3810; decide))
#print axioms c3810_4330_disprove

theorem c3810_3016_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3810 A op → L3016 A op) := by
  intro claim
  exact (by unfold L3016; decide : ¬ L3016 Bool m0) (claim Bool m0 (by unfold L3810; decide))
#print axioms c3810_3016_disprove

theorem c3810_912_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3810 A op → L912 A op) := by
  intro claim
  exact (by unfold L912; decide : ¬ L912 Bool m0) (claim Bool m0 (by unfold L3810; decide))
#print axioms c3810_912_disprove

theorem c3810_2378_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3810 A op → L2378 A op) := by
  intro claim
  exact (by unfold L2378; decide : ¬ L2378 Bool m0) (claim Bool m0 (by unfold L3810; decide))
#print axioms c3810_2378_disprove

theorem c3810_414_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3810 A op → L414 A op) := by
  intro claim
  exact (by unfold L414; decide : ¬ L414 Bool m0) (claim Bool m0 (by unfold L3810; decide))
#print axioms c3810_414_disprove

theorem c3810_3436_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3810 A op → L3436 A op) := by
  intro claim
  exact (by unfold L3436; decide : ¬ L3436 Bool m6) (claim Bool m6 (by unfold L3810; decide))
#print axioms c3810_3436_disprove

theorem c3810_3875_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3810 A op → L3875 A op) := by
  intro claim
  exact (by unfold L3875; decide : ¬ L3875 Bool m6) (claim Bool m6 (by unfold L3810; decide))
#print axioms c3810_3875_disprove
