import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L108 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y y) y))
def L109 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y y) z))
def L111 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) y))
def L361 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) x)
def L1039 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op x y)) y))
def L1060 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op z y)) y))
def L1246 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y x) z) z))
def L1255 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y y) z) y))
def L1263 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) y) y))
def L1267 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) z) y))
def L1847 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) (op x x))
def L3915 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op x x)) y)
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

theorem c1263_108_prove : (∀ (A : Type) (op : A → A → A), L1263 A op → L108 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op (op v1 v1) v1)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op (op hole v1) v1))) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c1263_108_prove

theorem c109_1255_prove : (∀ (A : Type) (op : A → A → A), L109 A op → L1255 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 (op (op (op v1 v1) v2) v3)) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v3))) (Eq.symm (h (op (op v1 v1) v2) v1 v2)))) (Eq.symm (h v0 (op (op v1 v1) v2) v3)))
  exact (Eq.symm (derived2 x y z y))
#print axioms c109_1255_prove

theorem c109_3915_prove : (∀ (A : Type) (op : A → A → A), L109 A op → L3915 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op v1 v1)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h (op v1 v1) v0 v0)))) (Eq.symm (h v0 v1 (op (op v0 v0) v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (congrArg (fun hole => (op hole y)) (derived1 x x)))))
#print axioms c109_3915_prove

theorem c111_1039_prove : (∀ (A : Type) (op : A → A → A), L111 A op → L1039 A op) := by
  intro A op h x y
  exact (h x y (op x y))
#print axioms c111_1039_prove

theorem c111_1060_prove : (∀ (A : Type) (op : A → A → A), L111 A op → L1060 A op) := by
  intro A op h x y z
  exact (h x y (op z y))
#print axioms c111_1060_prove

theorem c111_3915_prove : (∀ (A : Type) (op : A → A → A), L111 A op → L3915 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op v1 v1)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v1))) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op (op v0 v0) v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (congrArg (fun hole => (op hole y)) (derived1 x x)))))
#print axioms c111_3915_prove
