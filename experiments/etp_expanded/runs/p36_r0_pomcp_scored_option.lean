import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L247 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) y)
def L278 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) z)
def L721 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op y z) z)))
def L1298 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op x z) x) w))
def L1630 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op (op x x) y))
def L2161 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) (op x x))
def L2765 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op z w)) x)
def L4226 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) x) y)
def L4648 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) x) = (op (op z y) w)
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

theorem c1298_34_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L34 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op v2 v0) v2) v0)))) (Eq.symm (h (op (op (op v1 v0) v1) v0) v2 v0 v0)))
  exact (Eq.symm (derived1 (op y z) x x))
#print axioms c1298_34_prove

theorem c34_4226_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L4226 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op z z) x)))))
#print axioms c34_4226_prove

theorem c1298_4226_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L4226 A op) := fun A op h => c34_4226_prove A op (c1298_34_prove A op h)
#print axioms c1298_4226_prove

theorem c34_2161_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2161 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) (op y z) x))) (derived1 x x))))
#print axioms c34_2161_prove

theorem c1298_2161_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L2161 A op) := fun A op h => c34_2161_prove A op (c1298_34_prove A op h)
#print axioms c1298_2161_prove

theorem c34_2765_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2765 A op) := by
  intro A op h w x y z
  exact (h x (op y y) (op z w))
#print axioms c34_2765_prove

theorem c1298_2765_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L2765 A op) := fun A op h => c34_2765_prove A op (c1298_34_prove A op h)
#print axioms c1298_2765_prove

theorem c1298_2_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L2 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op v2 v0) v2) v0)))) (Eq.symm (h (op (op (op v1 v0) v1) v0) v2 v0 v0)))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 v0 (op (op (op v0 v0) v0) v0) v1))
  exact (derived4 x y)
#print axioms c1298_2_prove

theorem c2_721_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L721 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_721_prove

theorem c1298_721_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L721 A op) := fun A op h => c2_721_prove A op (c1298_2_prove A op h)
#print axioms c1298_721_prove

theorem c2_278_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L278 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_278_prove

theorem c1298_278_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L278 A op) := fun A op h => c2_278_prove A op (c1298_2_prove A op h)
#print axioms c1298_278_prove

theorem c2_4648_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4648 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4648_prove

theorem c1298_4648_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L4648 A op) := fun A op h => c2_4648_prove A op (c1298_2_prove A op h)
#print axioms c1298_4648_prove

theorem c2_1630_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1630 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1630_prove

theorem c1298_1630_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L1630 A op) := fun A op h => c2_1630_prove A op (c1298_2_prove A op h)
#print axioms c1298_1630_prove

theorem c2_247_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L247 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_247_prove

theorem c1298_247_prove : (∀ (A : Type) (op : A → A → A), L1298 A op → L247 A op) := fun A op h => c2_247_prove A op (c1298_2_prove A op h)
#print axioms c1298_247_prove
