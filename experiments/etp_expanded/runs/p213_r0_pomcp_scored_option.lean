import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L181 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op y z))
def L275 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) y) z)
def L460 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z (op w z))))
def L783 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z z) y)))
def L1386 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z z) x) w))
def L2473 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y y) z)) y)
def L3214 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) z) y) x)
def L3240 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) z) w)
def L4466 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op (op z w) z)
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

theorem c1386_20_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L20 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op v0 v0) v2) v0)))) (Eq.symm (h (op (op (op v0 v0) v1) v0) v2 v0 v0)))
  exact (Eq.symm (derived1 y (op z y) x))
#print axioms c1386_20_prove

theorem c20_3240_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3240 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3240_prove

theorem c1386_3240_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L3240 A op) := fun A op h => c20_3240_prove A op (c1386_20_prove A op h)
#print axioms c1386_3240_prove

theorem c20_3214_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3214 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3214_prove

theorem c1386_3214_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L3214 A op) := fun A op h => c20_3214_prove A op (c1386_20_prove A op h)
#print axioms c1386_3214_prove

theorem c20_275_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L275 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_275_prove

theorem c1386_275_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L275 A op) := fun A op h => c20_275_prove A op (c1386_20_prove A op h)
#print axioms c1386_275_prove

theorem c20_4466_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4466 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4466_prove

theorem c1386_4466_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L4466 A op) := fun A op h => c20_4466_prove A op (c1386_20_prove A op h)
#print axioms c1386_4466_prove

theorem c20_783_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L783 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_783_prove

theorem c1386_783_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L783 A op) := fun A op h => c20_783_prove A op (c1386_20_prove A op h)
#print axioms c1386_783_prove

theorem c20_2473_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L2473 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_2473_prove

theorem c1386_2473_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L2473 A op) := fun A op h => c20_2473_prove A op (c1386_20_prove A op h)
#print axioms c1386_2473_prove

theorem c20_181_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L181 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_181_prove

theorem c1386_181_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L181 A op) := fun A op h => c20_181_prove A op (c1386_20_prove A op h)
#print axioms c1386_181_prove

theorem c20_460_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L460 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_460_prove

theorem c1386_460_prove : (∀ (A : Type) (op : A → A → A), L1386 A op → L460 A op) := fun A op h => c20_460_prove A op (c1386_20_prove A op h)
#print axioms c1386_460_prove
