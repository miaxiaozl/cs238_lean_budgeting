import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L14 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x y))
def L1276 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x x) x) y))
def L1289 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x y) y) y))
def L1316 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op y x) y) y))
def L1323 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op y y) x) y))
def L1325 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op y y) y) x))
def L1543 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z (op z x)))
def L2291 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x (op x x))) y)
def L2331 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y (op x y))) y)
def L2373 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op x z))) y)
def L2880 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y y)) z) z)
def L3932 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op y z)) z)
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

theorem c14_1316_prove : (∀ (A : Type) (op : A → A → A), L14 A op → L1316 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v1) v0) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v0 v1)))) (Eq.symm (h v1 (op v0 v1))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op hole y))) (derived1 y x))) (Eq.symm (h x y)))))
#print axioms c14_1316_prove

theorem c14_2373_prove : (∀ (A : Type) (op : A → A → A), L14 A op → L2373 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op (op v0 v1) v0) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v0 v1)))) (Eq.symm (h v1 (op v0 v1))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived1 y (op z (op x z)))) (Eq.symm (h x z)))))
#print axioms c14_2373_prove

theorem c14_1276_prove : (∀ (A : Type) (op : A → A → A), L14 A op → L1276 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v1) v0) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v0 v1)))) (Eq.symm (h v1 (op v0 v1))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op hole y))) (derived1 x x))) (Eq.symm (h x y)))))
#print axioms c14_1276_prove
