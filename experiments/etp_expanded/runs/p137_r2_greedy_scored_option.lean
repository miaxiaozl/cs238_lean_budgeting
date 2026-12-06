import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L509 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op x (op z w))))
def L546 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op z y))))
def L962 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op x z)))
def L2019 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op z x))
def L2027 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op w w))
def L2405 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op z y))) w)
def L3012 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) y) y)
def L3200 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) y) y) w)
def L4633 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op x z) z)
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

theorem c2405_6_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2405_6_prove

theorem c6_962_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L962 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_962_prove

theorem c2405_962_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L962 A op) := fun A op h => c6_962_prove A op (c2405_6_prove A op h)
#print axioms c2405_962_prove

theorem c6_4633_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4633 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4633_prove

theorem c2405_4633_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L4633 A op) := fun A op h => c6_4633_prove A op (c2405_6_prove A op h)
#print axioms c2405_4633_prove

theorem c6_509_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L509 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_509_prove

theorem c2405_509_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L509 A op) := fun A op h => c6_509_prove A op (c2405_6_prove A op h)
#print axioms c2405_509_prove

theorem c6_2027_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2027 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2027_prove

theorem c2405_2027_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L2027 A op) := fun A op h => c6_2027_prove A op (c2405_6_prove A op h)
#print axioms c2405_2027_prove

theorem c6_3200_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3200 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3200_prove

theorem c2405_3200_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L3200 A op) := fun A op h => c6_3200_prove A op (c2405_6_prove A op h)
#print axioms c2405_3200_prove

theorem c6_546_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L546 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_546_prove

theorem c2405_546_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L546 A op) := fun A op h => c6_546_prove A op (c2405_6_prove A op h)
#print axioms c2405_546_prove

theorem c6_3012_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3012 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3012_prove

theorem c2405_3012_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L3012 A op) := fun A op h => c6_3012_prove A op (c2405_6_prove A op h)
#print axioms c2405_3012_prove

theorem c6_2019_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2019 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2019_prove

theorem c2405_2019_prove : (∀ (A : Type) (op : A → A → A), L2405 A op → L2019 A op) := fun A op h => c6_2019_prove A op (c2405_6_prove A op h)
#print axioms c2405_2019_prove
