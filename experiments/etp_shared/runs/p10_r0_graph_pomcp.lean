import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L224 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) x)
def L242 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) x)
def L246 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) x)
def L2385 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op y y))) x)
def L2402 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op z y))) x)
def L2420 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w y))) x)
def L2425 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w z))) x)
def L2430 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w w))) x)
def L2517 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) y)) x)
def L2702 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op x z)) x)
def L3180 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) x) y) x)
def L3759 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y y) (op x y))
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

theorem c2425_2517_prove : (∀ (A : Type) (op : A → A → A), L2425 A op → L2517 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v0)) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v0 (op v0 (op v1 v0)) v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 (op v0 v0))) v0)))
  exact (Eq.symm (derived1 y (op x z) x))
#print axioms c2425_2517_prove

theorem c2425_3759_prove : (∀ (A : Type) (op : A → A → A), L2425 A op → L3759 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v0)) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v0 (op v0 (op v1 v0)) v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 (op v0 v0))) v0)))
  have derived4 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v1)) (Eq.symm (h v0 v0 v0 v0)))) (derived1 v0 (op v0 (op v0 (op v0 v0))) v1))
  exact (Eq.symm (derived4 y (op x y)))
#print axioms c2425_3759_prove

theorem c242_2517_prove : (∀ (A : Type) (op : A → A → A), L242 A op → L2517 A op) := by
  intro A op h x y z
  exact (h x y (op x z))
#print axioms c242_2517_prove

theorem c2425_246_prove : (∀ (A : Type) (op : A → A → A), L2425 A op → L246 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v1)) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 hole)) v2)) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h (op v0 (op v0 (op v0 v0))) v2 v0 v1)))
  exact (Eq.symm (derived2 y z x))
#print axioms c2425_246_prove

theorem c246_2430_prove : (∀ (A : Type) (op : A → A → A), L246 A op → L2430 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op v0 (op v1 (op v2 v2))) v3) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v3)) (Eq.symm (h (op v1 (op v2 v2)) v1 v2)))) (Eq.symm (h v3 v0 (op v1 (op v2 v2)))))
  exact (Eq.symm (derived2 y z w x))
#print axioms c246_2430_prove

theorem c2425_2430_prove : (∀ (A : Type) (op : A → A → A), L2425 A op → L2430 A op) := fun A op h => c246_2430_prove A op (c2425_246_prove A op h)
#print axioms c2425_2430_prove
