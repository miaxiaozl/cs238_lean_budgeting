import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L8 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op x x))
def L11 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y y))
def L436 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op y (op x x))))
def L820 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x x) (op y y)))
def L846 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y y) (op y y)))
def L850 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y y) (op z z)))
def L1049 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op y y)) y))
def L1223 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op (op (op x x) x) x))
def L1226 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op x x) y) y))
def L1252 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op y y) y) y))
def L3323 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op y (op z z)))
def L3725 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) (op y y))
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

theorem c1252_1223_prove : (∀ (A : Type) (op : A → A → A), L1252 A op → L1223 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c1252_1223_prove

theorem c11_436_prove : (∀ (A : Type) (op : A → A → A), L11 A op → L436 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op y hole))) (Eq.symm (h y x)))) (Eq.symm (h x y)))))
#print axioms c11_436_prove

theorem c11_850_prove : (∀ (A : Type) (op : A → A → A), L11 A op → L850 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h (op y y) z)))) (Eq.symm (h x y)))))
#print axioms c11_850_prove

theorem c11_3323_prove : (∀ (A : Type) (op : A → A → A), L11 A op → L3323 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h y z))))))
#print axioms c11_3323_prove

theorem c11_1049_prove : (∀ (A : Type) (op : A → A → A), L11 A op → L1049 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op hole y))) (Eq.symm (h y y)))) (Eq.symm (h x y)))))
#print axioms c11_1049_prove

theorem c11_3725_prove : (∀ (A : Type) (op : A → A → A), L11 A op → L3725 A op) := by
  intro A op h x y
  exact (h (op x y) y)
#print axioms c11_3725_prove

theorem c11_846_prove : (∀ (A : Type) (op : A → A → A), L11 A op → L846 A op) := by
  intro A op h x y
  exact (h x (op y y))
#print axioms c11_846_prove
