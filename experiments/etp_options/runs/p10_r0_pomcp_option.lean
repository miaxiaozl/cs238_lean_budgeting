import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L16 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y x))
def L23 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) x)
def L31 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) x)
def L716 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op y y) x)))
def L1075 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x (op x y)) x))
def L1184 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op z y)) x))
def L1528 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op y (op y x)))
def L1731 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op (op y y) x))
def L1934 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y y)) (op y x))
def L2137 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) y) (op y x))
def L3167 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) z) z) x)
def L3887 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y (op y x)) x)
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

theorem c1528_716_prove : (∀ (A : Type) (op : A → A → A), L1528 A op → L716 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op (op v0 v0) (op v0 v0)) (op (op v0 v0) v1)) = (op v0 (op v0 v1)) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op v0 v0) (op v0 v0)) (op (op v0 v0) hole))) (Eq.symm (h v1 v0)))) (Eq.symm (h (op v0 (op v0 v1)) (op v0 v0))))
  have derived2 : ∀ v0 v1 : A, v0 = (op v1 (op v1 (op (op v1 v1) v0))) := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 (op v1 v1)))) (derived1 v1 (op (op v1 v1) v0)))
  exact (derived2 x y)
#print axioms c1528_716_prove

theorem c16_1184_prove : (∀ (A : Type) (op : A → A → A), L16 A op → L1184 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op hole x))) (Eq.symm (h y z)))) (Eq.symm (h x y)))))
#print axioms c16_1184_prove

theorem c16_1934_prove : (∀ (A : Type) (op : A → A → A), L16 A op → L1934 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op y x))) (Eq.symm (h y y)))) (Eq.symm (h x y)))))
#print axioms c16_1934_prove

theorem c31_3167_prove : (∀ (A : Type) (op : A → A → A), L31 A op → L3167 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole z) x)) (Eq.symm (h z y)))) (Eq.symm (h x z)))))
#print axioms c31_3167_prove

theorem c31_1731_prove : (∀ (A : Type) (op : A → A → A), L31 A op → L1731 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op y y) x) y))) (Eq.symm (h x y)))))
#print axioms c31_1731_prove

theorem c16_3887_prove : (∀ (A : Type) (op : A → A → A), L16 A op → L3887 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (congrArg (fun hole => (op hole x)) (Eq.symm (h x y))))))
#print axioms c16_3887_prove

theorem c31_23_prove : (∀ (A : Type) (op : A → A → A), L31 A op → L23 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c31_23_prove

theorem c16_1731_prove : (∀ (A : Type) (op : A → A → A), L16 A op → L1731 A op) := by
  intro A op h x y
  exact (h x (op y y))
#print axioms c16_1731_prove
