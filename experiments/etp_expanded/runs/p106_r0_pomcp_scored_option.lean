import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L1599 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op z (op w y)))
def L1714 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z w) y))
def L1998 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op y z))
def L2445 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op x x) y)) z)
def L2560 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) z)) z)
def L3255 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x (op y x)))
def L3281 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op y (op y x)))
def L3284 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op y (op z x)))
def L3406 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op z z)))
def L3855 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) (op w u))
def L4390 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op (op y y) z)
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

theorem c3284_3255_prove : (∀ (A : Type) (op : A → A → A), L3284 A op → L3255 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3284_3255_prove

theorem c3284_1599_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3284 A op → L1599 A op) := by
  intro claim
  exact (by unfold L1599; decide : ¬ L1599 Bool m0) (claim Bool m0 (by unfold L3284; decide))
#print axioms c3284_1599_disprove

theorem c3284_3281_prove : (∀ (A : Type) (op : A → A → A), L3284 A op → L3281 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c3284_3281_prove

theorem c3284_3406_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3284 A op → L3406 A op) := by
  intro claim
  exact (by unfold L3406; decide : ¬ L3406 Bool m5) (claim Bool m5 (by unfold L3284; decide))
#print axioms c3284_3406_disprove

theorem c3284_1714_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3284 A op → L1714 A op) := by
  intro claim
  exact (by unfold L1714; decide : ¬ L1714 Bool m0) (claim Bool m0 (by unfold L3284; decide))
#print axioms c3284_1714_disprove

theorem c3284_4390_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3284 A op → L4390 A op) := by
  intro claim
  exact (by unfold L4390; decide : ¬ L4390 Bool m5) (claim Bool m5 (by unfold L3284; decide))
#print axioms c3284_4390_disprove

theorem c3284_3855_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3284 A op → L3855 A op) := by
  intro claim
  exact (by unfold L3855; decide : ¬ L3855 Bool m5) (claim Bool m5 (by unfold L3284; decide))
#print axioms c3284_3855_disprove

theorem c3284_2560_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3284 A op → L2560 A op) := by
  intro claim
  exact (by unfold L2560; decide : ¬ L2560 Bool m0) (claim Bool m0 (by unfold L3284; decide))
#print axioms c3284_2560_disprove

theorem c3284_1998_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3284 A op → L1998 A op) := by
  intro claim
  exact (by unfold L1998; decide : ¬ L1998 Bool m0) (claim Bool m0 (by unfold L3284; decide))
#print axioms c3284_1998_disprove

theorem c3284_2445_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3284 A op → L2445 A op) := by
  intro claim
  exact (by unfold L2445; decide : ¬ L2445 Bool m0) (claim Bool m0 (by unfold L3284; decide))
#print axioms c3284_2445_disprove
