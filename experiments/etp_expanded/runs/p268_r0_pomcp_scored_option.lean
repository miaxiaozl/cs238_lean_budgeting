import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L195 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z y))
def L331 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op z w))
def L598 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op z x))))
def L724 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z x) y)))
def L1590 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op y x)))
def L1674 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op z z) z))
def L1968 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op z z))
def L2938 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y x)) x) z)
def L4213 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) y) y)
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

theorem c195_6_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p p)) := h p p p
    have step1 : q = (op (op p p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c195_6_prove

theorem c6_331_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L331 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_331_prove

theorem c195_331_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L331 A op) := fun A op h => c6_331_prove A op (c195_6_prove A op h)
#print axioms c195_331_prove

theorem c6_724_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L724 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_724_prove

theorem c195_724_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L724 A op) := fun A op h => c6_724_prove A op (c195_6_prove A op h)
#print axioms c195_724_prove

theorem c6_1968_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1968 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1968_prove

theorem c195_1968_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L1968 A op) := fun A op h => c6_1968_prove A op (c195_6_prove A op h)
#print axioms c195_1968_prove

theorem c6_1590_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1590 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1590_prove

theorem c195_1590_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L1590 A op) := fun A op h => c6_1590_prove A op (c195_6_prove A op h)
#print axioms c195_1590_prove

theorem c6_1674_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1674 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1674_prove

theorem c195_1674_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L1674 A op) := fun A op h => c6_1674_prove A op (c195_6_prove A op h)
#print axioms c195_1674_prove

theorem c6_2938_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2938 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2938_prove

theorem c195_2938_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L2938 A op) := fun A op h => c6_2938_prove A op (c195_6_prove A op h)
#print axioms c195_2938_prove

theorem c6_598_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L598 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_598_prove

theorem c195_598_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L598 A op) := fun A op h => c6_598_prove A op (c195_6_prove A op h)
#print axioms c195_598_prove

theorem c6_4213_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4213 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4213_prove

theorem c195_4213_prove : (∀ (A : Type) (op : A → A → A), L195 A op → L4213 A op) := fun A op h => c6_4213_prove A op (c195_6_prove A op h)
#print axioms c195_4213_prove
