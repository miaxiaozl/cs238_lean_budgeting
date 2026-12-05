import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L49 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op y x)))
def L3255 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x (op y x)))
def L3308 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op x (op y x)))
def L3390 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x (op z w)))
def L3402 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op y z)))
def L3444 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op z u)))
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

theorem c3255_3390_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3255 A op → L3390 A op) := by
  intro claim
  exact (by unfold L3390; decide : ¬ L3390 Bool m2) (claim Bool m2 (by unfold L3255; decide))
#print axioms c3255_3390_disprove

theorem c7_3308_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3308 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h (op x y) x x)) (Eq.symm (Eq.trans rfl (h (op x (op x (op y x))) x x))))
#print axioms c7_3308_prove

theorem c3255_3308_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3255 A op → L3308 A op) := by
  intro claim
  exact (by unfold L3308; decide : ¬ L3308 Bool m2) (claim Bool m2 (by unfold L3255; decide))
#print axioms c3255_3308_disprove

theorem c3255_3444_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3255 A op → L3444 A op) := by
  intro claim
  exact (by unfold L3444; decide : ¬ L3444 Bool m2) (claim Bool m2 (by unfold L3255; decide))
#print axioms c3255_3444_disprove

theorem c7_3444_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3444 A op) := by
  intro A op h u w x y z
  exact (Eq.trans (Eq.trans rfl (h (op x y) u u)) (Eq.symm (Eq.trans rfl (h (op z (op w (op z u))) u u))))
#print axioms c7_3444_prove

theorem c7_3390_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3390 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h (op x y) w w)) (Eq.symm (Eq.trans rfl (h (op z (op x (op z w))) w w))))
#print axioms c7_3390_prove
