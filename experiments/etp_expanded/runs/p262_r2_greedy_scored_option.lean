import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L971 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z y) (op z w)))
def L1411 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) z) y))
def L1545 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z (op z z)))
def L1892 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x x)) (op z z))
def L1961 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z x)) (op x w))
def L2835 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w z)) u)
def L2843 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w u)) z)
def L3301 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op z (op w y)))
def L4694 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, (op (op x y) z) = (op (op w u) v)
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

theorem c1411_6_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1411_6_prove

theorem c6_1961_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1961 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1961_prove

theorem c1411_1961_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L1961 A op) := fun A op h => c6_1961_prove A op (c1411_6_prove A op h)
#print axioms c1411_1961_prove

theorem c6_2843_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2843 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2843_prove

theorem c1411_2843_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L2843 A op) := fun A op h => c6_2843_prove A op (c1411_6_prove A op h)
#print axioms c1411_2843_prove

theorem c6_4694_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4694 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4694_prove

theorem c1411_4694_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L4694 A op) := fun A op h => c6_4694_prove A op (c1411_6_prove A op h)
#print axioms c1411_4694_prove

theorem c6_2835_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2835 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2835_prove

theorem c1411_2835_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L2835 A op) := fun A op h => c6_2835_prove A op (c1411_6_prove A op h)
#print axioms c1411_2835_prove

theorem c6_1892_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1892 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1892_prove

theorem c1411_1892_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L1892 A op) := fun A op h => c6_1892_prove A op (c1411_6_prove A op h)
#print axioms c1411_1892_prove

theorem c6_3301_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3301 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3301_prove

theorem c1411_3301_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L3301 A op) := fun A op h => c6_3301_prove A op (c1411_6_prove A op h)
#print axioms c1411_3301_prove

theorem c6_1545_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1545 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1545_prove

theorem c1411_1545_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L1545 A op) := fun A op h => c6_1545_prove A op (c1411_6_prove A op h)
#print axioms c1411_1545_prove

theorem c6_971_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L971 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_971_prove

theorem c1411_971_prove : (∀ (A : Type) (op : A → A → A), L1411 A op → L971 A op) := fun A op h => c6_971_prove A op (c1411_6_prove A op h)
#print axioms c1411_971_prove
