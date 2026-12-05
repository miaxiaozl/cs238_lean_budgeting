import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L768 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op y z) w)))
def L803 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w z) z)))
def L1333 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) x) y))
def L2371 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op x y))) w)
def L2670 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op y x)) y)
def L2737 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op x y)) y)
def L2969 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y z)) w) y)
def L3531 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op z x) w))
def L3906 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z z)) y)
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

theorem c2371_6_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v0 (op v2 (op v0 (op v0 (op v0 v0))))) v0 v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 (op v0 v0))) v0)))
  exact (Eq.symm (derived1 y y x))
#print axioms c2371_6_prove

theorem c6_3531_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3531 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3531_prove

theorem c2371_3531_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L3531 A op) := fun A op h => c6_3531_prove A op (c2371_6_prove A op h)
#print axioms c2371_3531_prove

theorem c6_2737_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2737 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2737_prove

theorem c2371_2737_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L2737 A op) := fun A op h => c6_2737_prove A op (c2371_6_prove A op h)
#print axioms c2371_2737_prove

theorem c6_3906_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3906 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3906_prove

theorem c2371_3906_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L3906 A op) := fun A op h => c6_3906_prove A op (c2371_6_prove A op h)
#print axioms c2371_3906_prove

theorem c6_1333_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1333 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1333_prove

theorem c2371_1333_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L1333 A op) := fun A op h => c6_1333_prove A op (c2371_6_prove A op h)
#print axioms c2371_1333_prove

theorem c6_2969_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2969 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2969_prove

theorem c2371_2969_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L2969 A op) := fun A op h => c6_2969_prove A op (c2371_6_prove A op h)
#print axioms c2371_2969_prove

theorem c6_2670_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2670 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2670_prove

theorem c2371_2670_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L2670 A op) := fun A op h => c6_2670_prove A op (c2371_6_prove A op h)
#print axioms c2371_2670_prove

theorem c6_803_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L803 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_803_prove

theorem c2371_803_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L803 A op) := fun A op h => c6_803_prove A op (c2371_6_prove A op h)
#print axioms c2371_803_prove

theorem c6_768_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L768 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_768_prove

theorem c2371_768_prove : (∀ (A : Type) (op : A → A → A), L2371 A op → L768 A op) := fun A op h => c6_768_prove A op (c2371_6_prove A op h)
#print axioms c2371_768_prove
