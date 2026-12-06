import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L3 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x x)
def L26 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) y)
def L268 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) z)
def L1933 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y y)) (op x z))
def L2622 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) x)) u)
def L2751 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op y z)) z)
def L2766 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op z w)) y)
def L2860 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op x y)) z) z)
def L3239 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) z) z)
def L3400 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op y x)))
def L3883 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op x z)) x)
def L4496 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op z y) w)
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

theorem c2860_2751_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2860 A op → L2751 A op) := by
  intro claim
  exact (by unfold L2751; decide : ¬ L2751 Bool m12) (claim Bool m12 (by unfold L2860; decide))
#print axioms c2860_2751_disprove

theorem c2860_1933_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2860 A op → L1933 A op) := by
  intro claim
  exact (by unfold L1933; decide : ¬ L1933 Bool m12) (claim Bool m12 (by unfold L2860; decide))
#print axioms c2860_1933_disprove

theorem c2860_3400_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2860 A op → L3400 A op) := by
  intro claim
  exact (by unfold L3400; decide : ¬ L3400 Bool m12) (claim Bool m12 (by unfold L2860; decide))
#print axioms c2860_3400_disprove

theorem c2860_3239_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2860 A op → L3239 A op) := by
  intro claim
  exact (by unfold L3239; decide : ¬ L3239 Bool m12) (claim Bool m12 (by unfold L2860; decide))
#print axioms c2860_3239_disprove

theorem c2860_2622_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2860 A op → L2622 A op) := by
  intro claim
  exact (by unfold L2622; decide : ¬ L2622 Bool m12) (claim Bool m12 (by unfold L2860; decide))
#print axioms c2860_2622_disprove

theorem c2860_2766_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2860 A op → L2766 A op) := by
  intro claim
  exact (by unfold L2766; decide : ¬ L2766 Bool m12) (claim Bool m12 (by unfold L2860; decide))
#print axioms c2860_2766_disprove

theorem c2860_3883_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2860 A op → L3883 A op) := by
  intro claim
  exact (by unfold L3883; decide : ¬ L3883 Bool m12) (claim Bool m12 (by unfold L2860; decide))
#print axioms c2860_3883_disprove

theorem c2860_4496_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2860 A op → L4496 A op) := by
  intro claim
  exact (by unfold L4496; decide : ¬ L4496 Bool m12) (claim Bool m12 (by unfold L2860; decide))
#print axioms c2860_4496_disprove
