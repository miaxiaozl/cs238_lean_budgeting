import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L145 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z z) w))
def L1085 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x (op y y)) x))
def L2028 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op w u))
def L2341 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y (op y y))) y)
def L2437 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op w u))) z)
def L2672 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op y y)) x)
def L2760 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op z y)) w)
def L3359 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y (op z y)))
def L4421 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op z y) z)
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

theorem c2341_2672_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L2672 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p
    have step1 : q = (op (op p (op p (op p p))) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2341_2672_prove

theorem c2341_1085_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L1085 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p
    have step1 : q = (op (op p (op p (op p p))) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2341_1085_prove

theorem c2341_7_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p
    have step1 : q = (op (op p (op p (op p p))) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2341_7_prove

theorem c7_2760_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2760 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2760_prove

theorem c2341_2760_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L2760 A op) := fun A op h => c7_2760_prove A op (c2341_7_prove A op h)
#print axioms c2341_2760_prove

theorem c7_2028_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2028 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2028_prove

theorem c2341_2028_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L2028 A op) := fun A op h => c7_2028_prove A op (c2341_7_prove A op h)
#print axioms c2341_2028_prove

theorem c7_4421_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4421 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4421_prove

theorem c2341_4421_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L4421 A op) := fun A op h => c7_4421_prove A op (c2341_7_prove A op h)
#print axioms c2341_4421_prove

theorem c7_2437_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2437 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2437_prove

theorem c2341_2437_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L2437 A op) := fun A op h => c7_2437_prove A op (c2341_7_prove A op h)
#print axioms c2341_2437_prove

theorem c7_3359_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3359 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3359_prove

theorem c2341_3359_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L3359 A op) := fun A op h => c7_3359_prove A op (c2341_7_prove A op h)
#print axioms c2341_3359_prove

theorem c7_145_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L145 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_145_prove

theorem c2341_145_prove : (∀ (A : Type) (op : A → A → A), L2341 A op → L145 A op) := fun A op h => c7_145_prove A op (c2341_7_prove A op h)
#print axioms c2341_145_prove
