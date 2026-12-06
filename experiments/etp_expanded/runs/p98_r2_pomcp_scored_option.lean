import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L983 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) (op y z)))
def L999 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op y x)))
def L1504 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op y z)))
def L1832 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x (op x x)) (op x x))
def L1965 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z x)) (op y w))
def L2204 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op z y))
def L2918 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op x y)) z) w)
def L3004 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z y)) w) z)
def L4510 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x y) x)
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

theorem c2204_1832_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L1832 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) (op p p)) := h p p p
    have step1 : q = (op (op (op p p) p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2204_1832_prove

theorem c2204_7_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) (op p p)) := h p p p
    have step1 : q = (op (op (op p p) p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2204_7_prove

theorem c7_1504_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1504 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1504_prove

theorem c2204_1504_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L1504 A op) := fun A op h => c7_1504_prove A op (c2204_7_prove A op h)
#print axioms c2204_1504_prove

theorem c7_999_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L999 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_999_prove

theorem c2204_999_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L999 A op) := fun A op h => c7_999_prove A op (c2204_7_prove A op h)
#print axioms c2204_999_prove

theorem c7_2918_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2918 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2918_prove

theorem c2204_2918_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L2918 A op) := fun A op h => c7_2918_prove A op (c2204_7_prove A op h)
#print axioms c2204_2918_prove

theorem c7_3004_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3004 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3004_prove

theorem c2204_3004_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L3004 A op) := fun A op h => c7_3004_prove A op (c2204_7_prove A op h)
#print axioms c2204_3004_prove

theorem c7_1965_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1965 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1965_prove

theorem c2204_1965_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L1965 A op) := fun A op h => c7_1965_prove A op (c2204_7_prove A op h)
#print axioms c2204_1965_prove

theorem c7_983_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L983 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_983_prove

theorem c2204_983_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L983 A op) := fun A op h => c7_983_prove A op (c2204_7_prove A op h)
#print axioms c2204_983_prove

theorem c7_4510_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4510 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4510_prove

theorem c2204_4510_prove : (∀ (A : Type) (op : A → A → A), L2204 A op → L4510 A op) := fun A op h => c7_4510_prove A op (c2204_7_prove A op h)
#print axioms c2204_4510_prove
