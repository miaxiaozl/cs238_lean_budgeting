import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L286 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) x)
def L1521 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op x (op z x)))
def L2525 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x z) w)) x)
def L2546 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y y) z)) x)
def L2915 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x y)) z) x)
def L2942 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y x)) z) x)
def L2952 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y y)) z) x)
def L2998 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z y)) z) x)
def L3546 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op x x) y))
def L3952 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op x x)) y)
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

theorem c2952_286_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L286 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op (op v0 (op v0 v0)) (op v0 (op v0 v0))))))) (Eq.symm (h v1 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 (op (op y y) z) x))
#print axioms c2952_286_prove

theorem c286_2915_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L2915 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op (op y (op x y)) z) x))
#print axioms c286_2915_prove

theorem c2952_2915_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L2915 A op) := fun A op h => c286_2915_prove A op (c2952_286_prove A op h)
#print axioms c2952_2915_prove

theorem c286_2546_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L2546 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op y (op (op y y) z)) x))
#print axioms c286_2546_prove

theorem c2952_2546_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L2546 A op) := fun A op h => c286_2546_prove A op (c2952_286_prove A op h)
#print axioms c2952_2546_prove

theorem c286_2942_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L2942 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op (op y (op y x)) z) x))
#print axioms c286_2942_prove

theorem c2952_2942_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L2942 A op) := fun A op h => c286_2942_prove A op (c2952_286_prove A op h)
#print axioms c2952_2942_prove

theorem c286_2998_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L2998 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op (op y (op z y)) z) x))
#print axioms c286_2998_prove

theorem c2952_2998_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L2998 A op) := fun A op h => c286_2998_prove A op (c2952_286_prove A op h)
#print axioms c2952_2998_prove

theorem c286_1521_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L1521 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (derived1 (op y y) (op x (op z x)))) (congrArg (fun hole => (op x hole)) (derived1 z x))) (derived1 x x))))
#print axioms c286_1521_prove

theorem c2952_1521_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L1521 A op) := fun A op h => c286_1521_prove A op (c2952_286_prove A op h)
#print axioms c2952_1521_prove

theorem c286_3546_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L3546 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (derived1 (op x x) y))) (derived1 y y))))
#print axioms c286_3546_prove

theorem c2952_3546_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L3546 A op) := fun A op h => c286_3546_prove A op (c2952_286_prove A op h)
#print axioms c2952_3546_prove

theorem c286_3952_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L3952 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans rfl (derived1 (op y (op x x)) y))))
#print axioms c286_3952_prove

theorem c2952_3952_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L3952 A op) := fun A op h => c286_3952_prove A op (c2952_286_prove A op h)
#print axioms c2952_3952_prove

theorem c286_2525_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L2525 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op y (op (op x z) w)) x))
#print axioms c286_2525_prove

theorem c2952_2525_prove : (∀ (A : Type) (op : A → A → A), L2952 A op → L2525 A op) := fun A op h => c286_2525_prove A op (c2952_286_prove A op h)
#print axioms c2952_2525_prove
