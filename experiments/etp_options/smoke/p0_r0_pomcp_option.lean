import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L14 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x y))
def L883 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x y) (op y y)))
def L895 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op y z)))
def L1020 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op (op x (op x x)) x))
def L1086 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x (op y y)) y))
def L1090 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op y z)) z))
def L1098 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op z y)) z))
def L1117 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op x z)) z))
def L1293 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x y) z) z))
def L1526 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op y (op x y)))
def L3282 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op y (op y y)))
def L4525 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op y x) z)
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

theorem c1090_1086_prove : (∀ (A : Type) (op : A → A → A), L1090 A op → L1086 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c1090_1086_prove

theorem c1086_1020_prove : (∀ (A : Type) (op : A → A → A), L1086 A op → L1020 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c1086_1020_prove

theorem c1090_1020_prove : (∀ (A : Type) (op : A → A → A), L1090 A op → L1020 A op) := fun A op h => c1086_1020_prove A op (c1090_1086_prove A op h)
#print axioms c1090_1020_prove

theorem c14_1020_prove : (∀ (A : Type) (op : A → A → A), L14 A op → L1020 A op) := by
  intro A op h x
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x (op x x)) x))) (Eq.symm (h x x)))))
#print axioms c14_1020_prove
