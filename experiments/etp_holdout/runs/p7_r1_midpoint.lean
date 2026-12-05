import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L619 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op (op y x) x)))
def L649 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op z x) x)))
def L654 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op z y) y)))
def L723 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z x) x)))
def L777 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op z x) w)))
def L800 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w y) u)))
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

theorem c2_800_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L800 A op) := by
  intro A op h u w x y z
  exact (Eq.trans (Eq.trans rfl (h x u)) (Eq.symm (Eq.trans rfl (h (op y (op z (op (op w y) u))) u))))
#print axioms c2_800_prove

theorem c723_654_disprove : ¬ (∀ (A : Type) (op : A → A → A), L723 A op → L654 A op) := by
  intro claim
  exact (by unfold L654; decide : ¬ L654 Bool m10) (claim Bool m10 (by unfold L723; decide))
#print axioms c723_654_disprove

theorem c723_619_prove : (∀ (A : Type) (op : A → A → A), L723 A op → L619 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x y)) (Eq.symm rfl))
#print axioms c723_619_prove

theorem c723_800_disprove : ¬ (∀ (A : Type) (op : A → A → A), L723 A op → L800 A op) := by
  intro claim
  exact (by unfold L800; decide : ¬ L800 Bool m10) (claim Bool m10 (by unfold L723; decide))
#print axioms c723_800_disprove

theorem c2_654_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L654 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op x (op y (op (op z y) y))) x))))
#print axioms c2_654_prove

theorem c2_649_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L649 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op x (op y (op (op z x) x))) x))))
#print axioms c2_649_prove
