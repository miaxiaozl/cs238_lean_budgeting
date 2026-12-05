import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L817 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op (op x x) (op x x)))
def L836 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) (op y y)))
def L910 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y x) (op y y)))
def L919 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y y) (op y x)))
def L963 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z y) (op x w)))
def L966 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op y z)))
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

theorem c919_910_disprove : ¬ (∀ (A : Type) (op : A → A → A), L919 A op → L910 A op) := by
  intro claim
  exact (by unfold L910; decide : ¬ L910 Bool m10) (claim Bool m10 (by unfold L919; decide))
#print axioms c919_910_disprove

theorem c963_817_prove : (∀ (A : Type) (op : A → A → A), L963 A op → L817 A op) := by
  intro A op h x
  exact (Eq.trans (Eq.trans rfl (h x x x x)) (Eq.symm rfl))
#print axioms c963_817_prove

theorem c919_817_prove : (∀ (A : Type) (op : A → A → A), L919 A op → L817 A op) := by
  intro A op h x
  exact (Eq.trans (Eq.trans rfl (h x x)) (Eq.symm rfl))
#print axioms c919_817_prove

theorem c919_836_disprove : ¬ (∀ (A : Type) (op : A → A → A), L919 A op → L836 A op) := by
  intro claim
  exact (by unfold L836; decide : ¬ L836 Bool m6) (claim Bool m6 (by unfold L919; decide))
#print axioms c919_836_disprove

theorem c2_966_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L966 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op y (op (op z y) (op y z))) x))))
#print axioms c2_966_prove

theorem c2_836_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L836 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op x (op (op y x) (op y y))) x))))
#print axioms c2_836_prove

theorem c2_910_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L910 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op y (op (op y x) (op y y))) x))))
#print axioms c2_910_prove

theorem c919_966_disprove : ¬ (∀ (A : Type) (op : A → A → A), L919 A op → L966 A op) := by
  intro claim
  exact (by unfold L966; decide : ¬ L966 Bool m6) (claim Bool m6 (by unfold L919; decide))
#print axioms c919_966_disprove
