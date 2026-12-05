import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L14 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x y))
def L464 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op x (op x y))))
def L511 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op y (op x y))))
def L543 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op y z))))
def L556 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op x z))))
def L562 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op z x))))
def L572 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op x y))))
def L746 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op x y) z)))
def L1558 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x (op y z)))
def L2079 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) (op z y))
def L2113 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) (op y z))
def L2135 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) y) (op x y))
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

theorem c556_562_prove : (∀ (A : Type) (op : A → A → A), L556 A op → L562 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v1 v0) v0)))) (Eq.symm (h (op v1 v0) v0 (op v1 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op z (op y hole)))) (derived1 z x))) (Eq.symm (h x y z)))))
#print axioms c556_562_prove

theorem c556_511_prove : (∀ (A : Type) (op : A → A → A), L556 A op → L511 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c556_511_prove

theorem c14_746_prove : (∀ (A : Type) (op : A → A → A), L14 A op → L746 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h (op x y) z)))) (Eq.symm (h x y)))))
#print axioms c14_746_prove

theorem c14_2135_prove : (∀ (A : Type) (op : A → A → A), L14 A op → L2135 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v1) v0) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v0 v1)))) (Eq.symm (h v1 (op v0 v1))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op x y))) (derived1 y y))) (Eq.symm (h x y)))))
#print axioms c14_2135_prove

theorem c14_1558_prove : (∀ (A : Type) (op : A → A → A), L14 A op → L1558 A op) := by
  intro A op h x y z
  exact (h x (op y z))
#print axioms c14_1558_prove
