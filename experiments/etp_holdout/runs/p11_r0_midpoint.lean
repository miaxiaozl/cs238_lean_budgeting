import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L2293 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x (op x y))) x)
def L2296 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op x z))) x)
def L2304 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x (op y y))) y)
def L2391 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op y z))) z)
def L2392 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op y z))) w)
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

theorem c2_2304_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2304 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op (op y (op x (op y y))) y) x))))
#print axioms c2_2304_prove

theorem c2392_2293_prove : (∀ (A : Type) (op : A → A → A), L2392 A op → L2293 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x x)) (Eq.symm (Eq.trans rfl (h x (op (op y (op x (op x y))) x) x x))))
#print axioms c2392_2293_prove

theorem c2391_2293_prove : (∀ (A : Type) (op : A → A → A), L2391 A op → L2293 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op y (op x (op x y))) x) x x))))
#print axioms c2391_2293_prove

theorem c2392_2296_prove : (∀ (A : Type) (op : A → A → A), L2392 A op → L2296 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x x)) (Eq.symm (Eq.trans rfl (h x (op (op y (op x (op x z))) x) x x))))
#print axioms c2392_2296_prove

theorem c5_2296_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2296 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (Eq.symm (h x (op y (op x (op x z))))))))
#print axioms c5_2296_prove

theorem c5_2293_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2293 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (Eq.symm (h x (op y (op x (op x y))))))))
#print axioms c5_2293_prove

theorem c2391_2304_prove : (∀ (A : Type) (op : A → A → A), L2391 A op → L2304 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op y (op x (op y y))) y) x x))))
#print axioms c2391_2304_prove

theorem c2391_2296_prove : (∀ (A : Type) (op : A → A → A), L2391 A op → L2296 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op y (op x (op x z))) x) x x))))
#print axioms c2391_2296_prove

theorem c2_2296_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2296 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op (op y (op x (op x z))) x) x))))
#print axioms c2_2296_prove

theorem c2_2293_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2293 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op (op y (op x (op x y))) x) x))))
#print axioms c2_2293_prove

theorem c2392_2304_prove : (∀ (A : Type) (op : A → A → A), L2392 A op → L2304 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x x)) (Eq.symm (Eq.trans rfl (h x (op (op y (op x (op y y))) y) x x))))
#print axioms c2392_2304_prove
