import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L483 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op x x))))
def L1079 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op x z)) y))
def L2065 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) y) (op y z))
def L2905 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x x)) z) x)
def L3253 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x (op x x)))
def L3318 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y (op y x)))
def L3508 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op (op x x) x))
def L3999 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op x z)) w)
def L4065 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op (op (op x x) x) x)
def L4074 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x y) y) y)
def L4691 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op w z) y)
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

theorem c3318_483_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3318 A op → L483 A op) := by
  intro claim
  exact (by unfold L483; decide : ¬ L483 Bool m0) (claim Bool m0 (by unfold L3318; decide))
#print axioms c3318_483_disprove

theorem c3318_3253_prove : (∀ (A : Type) (op : A → A → A), L3318 A op → L3253 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c3318_3253_prove

theorem c3318_2905_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3318 A op → L2905 A op) := by
  intro claim
  exact (by unfold L2905; decide : ¬ L2905 Bool m0) (claim Bool m0 (by unfold L3318; decide))
#print axioms c3318_2905_disprove

theorem c3318_2065_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3318 A op → L2065 A op) := by
  intro claim
  exact (by unfold L2065; decide : ¬ L2065 Bool m0) (claim Bool m0 (by unfold L3318; decide))
#print axioms c3318_2065_disprove

theorem c3318_3999_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3318 A op → L3999 A op) := by
  intro claim
  exact (by unfold L3999; decide : ¬ L3999 Bool m3) (claim Bool m3 (by unfold L3318; decide))
#print axioms c3318_3999_disprove

theorem c3318_1079_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3318 A op → L1079 A op) := by
  intro claim
  exact (by unfold L1079; decide : ¬ L1079 Bool m0) (claim Bool m0 (by unfold L3318; decide))
#print axioms c3318_1079_disprove

theorem c3318_4074_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3318 A op → L4074 A op) := by
  intro claim
  exact (by unfold L4074; decide : ¬ L4074 Bool m4) (claim Bool m4 (by unfold L3318; decide))
#print axioms c3318_4074_disprove

theorem c3318_3508_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3318 A op → L3508 A op) := by
  intro claim
  exact (by unfold L3508; decide : ¬ L3508 Bool m4) (claim Bool m4 (by unfold L3318; decide))
#print axioms c3318_3508_disprove

theorem c3318_4691_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3318 A op → L4691 A op) := by
  intro claim
  exact (by unfold L4691; decide : ¬ L4691 Bool m3) (claim Bool m3 (by unfold L3318; decide))
#print axioms c3318_4691_disprove
