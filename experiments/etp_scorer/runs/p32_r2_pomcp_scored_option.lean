import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L28 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) x)
def L55 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op y x)))
def L62 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op x x)))
def L645 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op y z) x)))
def L1454 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op y (op y x)))
def L1481 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op x (op y x)))
def L1488 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op y (op x x)))
def L1491 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op y (op y x)))
def L1713 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z w) x))
def L2100 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) y) (op y x))
def L2212 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op x x))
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

theorem c5_645_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L645 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op y hole))) (Eq.symm (h x (op y z))))) (congrArg (fun hole => (op x hole)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c5_645_prove

theorem c5_2100_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2100 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op y x) (op (op y x) y)))) (Eq.symm (h x y)))))
#print axioms c5_2100_prove

theorem c5_1713_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1713 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op y x) hole)) (Eq.symm (h x (op z w))))) (Eq.symm (h x (op y x))))))
#print axioms c5_1713_prove

theorem c5_1488_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1488 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op y (op x x)) (op y x)))) (Eq.symm (h (op x x) y))) (Eq.symm (h x x)))))
#print axioms c5_1488_prove

theorem c5_1454_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1454 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op y (op y x)) (op x y)))) (Eq.symm (h (op y x) y))) (Eq.symm (h x y)))))
#print axioms c5_1454_prove

theorem c5_62_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L62 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op x (op x x)) y))) (Eq.symm (h (op x x) x))) (Eq.symm (h x x)))))
#print axioms c5_62_prove

theorem c5_1481_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1481 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op x (op y x)) (op y x)))) (congrArg (fun hole => (op x hole)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c5_1481_prove

theorem c5_2212_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2212 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) (op (op y z) w)))) (Eq.symm (h x x)))))
#print axioms c5_2212_prove
