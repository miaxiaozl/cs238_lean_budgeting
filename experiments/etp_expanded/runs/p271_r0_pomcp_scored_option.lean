import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L254 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) u)
def L607 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op w u))))
def L1591 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op y y)))
def L1838 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x y)) (op x y))
def L2023 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op z u))
def L3349 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x (op z y)))
def L3383 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x (op y x)))
def L3428 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z (op w w)))
def L3577 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op (op z w) x))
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

theorem c254_2023_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L2023 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p p
    have step1 : q = (op (op p (op p p)) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c254_2023_prove

theorem c254_7_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p p
    have step1 : q = (op (op p (op p p)) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c254_7_prove

theorem c7_3383_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3383 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3383_prove

theorem c254_3383_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L3383 A op) := fun A op h => c7_3383_prove A op (c254_7_prove A op h)
#print axioms c254_3383_prove

theorem c7_3428_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3428 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3428_prove

theorem c254_3428_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L3428 A op) := fun A op h => c7_3428_prove A op (c254_7_prove A op h)
#print axioms c254_3428_prove

theorem c7_3349_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3349 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3349_prove

theorem c254_3349_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L3349 A op) := fun A op h => c7_3349_prove A op (c254_7_prove A op h)
#print axioms c254_3349_prove

theorem c7_1838_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1838 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1838_prove

theorem c254_1838_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L1838 A op) := fun A op h => c7_1838_prove A op (c254_7_prove A op h)
#print axioms c254_1838_prove

theorem c7_1591_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1591 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1591_prove

theorem c254_1591_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L1591 A op) := fun A op h => c7_1591_prove A op (c254_7_prove A op h)
#print axioms c254_1591_prove

theorem c7_3577_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3577 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3577_prove

theorem c254_3577_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L3577 A op) := fun A op h => c7_3577_prove A op (c254_7_prove A op h)
#print axioms c254_3577_prove

theorem c7_607_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L607 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_607_prove

theorem c254_607_prove : (∀ (A : Type) (op : A → A → A), L254 A op → L607 A op) := fun A op h => c7_607_prove A op (c254_7_prove A op h)
#print axioms c254_607_prove
