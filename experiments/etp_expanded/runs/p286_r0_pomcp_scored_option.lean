import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L699 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op z w) y)))
def L737 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op z w) z)))
def L1509 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z (op z w)))
def L1600 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op z (op w z)))
def L1917 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x z)) (op w y))
def L2521 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) z)) x)
def L2668 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op x z)) w)
def L2709 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) (op y y)) x)
def L3560 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op y y) z))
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

theorem c737_2_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op (op p p) p))) := h p p p p
    have step1 : q = (op p (op p (op (op p p) p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c737_2_prove

theorem c2_699_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L699 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_699_prove

theorem c737_699_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L699 A op) := fun A op h => c2_699_prove A op (c737_2_prove A op h)
#print axioms c737_699_prove

theorem c2_2521_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2521 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2521_prove

theorem c737_2521_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L2521 A op) := fun A op h => c2_2521_prove A op (c737_2_prove A op h)
#print axioms c737_2521_prove

theorem c2_3560_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3560 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3560_prove

theorem c737_3560_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L3560 A op) := fun A op h => c2_3560_prove A op (c737_2_prove A op h)
#print axioms c737_3560_prove

theorem c2_1600_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1600 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1600_prove

theorem c737_1600_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L1600 A op) := fun A op h => c2_1600_prove A op (c737_2_prove A op h)
#print axioms c737_1600_prove

theorem c2_2709_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2709 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2709_prove

theorem c737_2709_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L2709 A op) := fun A op h => c2_2709_prove A op (c737_2_prove A op h)
#print axioms c737_2709_prove

theorem c2_1509_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1509 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1509_prove

theorem c737_1509_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L1509 A op) := fun A op h => c2_1509_prove A op (c737_2_prove A op h)
#print axioms c737_1509_prove

theorem c2_2668_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2668 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2668_prove

theorem c737_2668_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L2668 A op) := fun A op h => c2_2668_prove A op (c737_2_prove A op h)
#print axioms c737_2668_prove

theorem c2_1917_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1917 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1917_prove

theorem c737_1917_prove : (∀ (A : Type) (op : A → A → A), L737 A op → L1917 A op) := fun A op h => c2_1917_prove A op (c737_2_prove A op h)
#print axioms c737_1917_prove
