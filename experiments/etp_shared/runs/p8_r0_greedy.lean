import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L109 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y y) z))
def L818 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x x) (op x y)))
def L819 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x x) (op y x)))
def L834 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y x) (op x z)))
def L843 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y y) (op x y)))
def L844 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y y) (op x z)))
def L848 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y y) (op z x)))
def L849 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y y) (op z y)))
def L854 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op x z)))
def L1257 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y y) z) w))
def L1851 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) (op y y))
def L1860 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) (op y x))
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

theorem c109_848_prove : (∀ (A : Type) (op : A → A → A), L109 A op → L848 A op) := by
  intro A op h x y z
  exact (h x y (op z x))
#print axioms c109_848_prove

theorem c109_819_prove : (∀ (A : Type) (op : A → A → A), L109 A op → L819 A op) := by
  intro A op h x y
  exact (h x x (op y x))
#print axioms c109_819_prove

theorem c844_843_prove : (∀ (A : Type) (op : A → A → A), L844 A op → L843 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c844_843_prove

theorem c844_818_prove : (∀ (A : Type) (op : A → A → A), L844 A op → L818 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c844_818_prove

theorem c109_1257_prove : (∀ (A : Type) (op : A → A → A), L109 A op → L1257 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 (op (op (op v1 v1) v2) v3)) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v3))) (Eq.symm (h (op (op v1 v1) v2) v1 v2)))) (Eq.symm (h v0 (op (op v1 v1) v2) v3)))
  exact (Eq.symm (derived2 x y z w))
#print axioms c109_1257_prove

theorem c109_849_prove : (∀ (A : Type) (op : A → A → A), L109 A op → L849 A op) := by
  intro A op h x y z
  exact (h x y (op z y))
#print axioms c109_849_prove
