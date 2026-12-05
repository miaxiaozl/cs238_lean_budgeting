import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L751 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op x z) w)))
def L1368 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) x) z))
def L3008 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) x) y)
def L3473 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op x x) z))
def L3894 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op y z)) y)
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

theorem c6_3894_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3894 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op (op y (op y z)) y) x))))
#print axioms c6_3894_prove

theorem c6_751_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L751 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w)) (Eq.symm (Eq.trans rfl (h (op y (op z (op (op x z) w))) w))))
#print axioms c6_751_prove

theorem c1368_3473_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1368 A op → L3473 A op) := by
  intro claim
  exact (by unfold L3473; decide : ¬ L3473 Bool m6) (claim Bool m6 (by unfold L1368; decide))
#print axioms c1368_3473_disprove

theorem c3008_751_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3008 A op → L751 A op) := by
  intro claim
  exact (by unfold L751; decide : ¬ L751 Bool m6) (claim Bool m6 (by unfold L3008; decide))
#print axioms c3008_751_disprove

theorem c2_3473_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3473 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h (op x x) x)) (Eq.symm (Eq.trans rfl (h (op y (op (op x x) z)) x))))
#print axioms c2_3473_prove

theorem c1368_751_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1368 A op → L751 A op) := by
  intro claim
  exact (by unfold L751; decide : ¬ L751 Bool m6) (claim Bool m6 (by unfold L1368; decide))
#print axioms c1368_751_disprove

theorem c2_3894_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3894 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h (op x x) x)) (Eq.symm (Eq.trans rfl (h (op (op y (op y z)) y) x))))
#print axioms c2_3894_prove

theorem c3008_3473_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3008 A op → L3473 A op) := by
  intro claim
  exact (by unfold L3473; decide : ¬ L3473 Bool m6) (claim Bool m6 (by unfold L3008; decide))
#print axioms c3008_3473_disprove

theorem c2_751_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L751 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w)) (Eq.symm (Eq.trans rfl (h (op y (op z (op (op x z) w))) w))))
#print axioms c2_751_prove

theorem c6_3473_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3473 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op y (op (op x x) z)) x))))
#print axioms c6_3473_prove

theorem c3008_3894_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3008 A op → L3894 A op) := by
  intro claim
  exact (by unfold L3894; decide : ¬ L3894 Bool m6) (claim Bool m6 (by unfold L3008; decide))
#print axioms c3008_3894_disprove

theorem c1368_3894_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1368 A op → L3894 A op) := by
  intro claim
  exact (by unfold L3894; decide : ¬ L3894 Bool m6) (claim Bool m6 (by unfold L1368; decide))
#print axioms c1368_3894_disprove
