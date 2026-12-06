import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L197 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op z w))
def L229 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y x)) y)
def L730 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op z y) w)))
def L1415 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) w) x))
def L2582 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z x) w)) w)
def L2892 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) z) z)
def L3083 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) y) z) z)
def L3404 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op z x)))
def L4370 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op z (op y w))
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

theorem c197_6_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p p)) := h p p p p
    have step1 : q = (op (op p p) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c197_6_prove

theorem c6_229_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L229 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_229_prove

theorem c197_229_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L229 A op) := fun A op h => c6_229_prove A op (c197_6_prove A op h)
#print axioms c197_229_prove

theorem c6_2582_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2582 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2582_prove

theorem c197_2582_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L2582 A op) := fun A op h => c6_2582_prove A op (c197_6_prove A op h)
#print axioms c197_2582_prove

theorem c6_1415_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1415 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1415_prove

theorem c197_1415_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L1415 A op) := fun A op h => c6_1415_prove A op (c197_6_prove A op h)
#print axioms c197_1415_prove

theorem c6_3404_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3404 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3404_prove

theorem c197_3404_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L3404 A op) := fun A op h => c6_3404_prove A op (c197_6_prove A op h)
#print axioms c197_3404_prove

theorem c6_4370_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4370 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4370_prove

theorem c197_4370_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L4370 A op) := fun A op h => c6_4370_prove A op (c197_6_prove A op h)
#print axioms c197_4370_prove

theorem c6_3083_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3083 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3083_prove

theorem c197_3083_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L3083 A op) := fun A op h => c6_3083_prove A op (c197_6_prove A op h)
#print axioms c197_3083_prove

theorem c6_2892_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2892 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2892_prove

theorem c197_2892_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L2892 A op) := fun A op h => c6_2892_prove A op (c197_6_prove A op h)
#print axioms c197_2892_prove

theorem c6_730_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L730 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_730_prove

theorem c197_730_prove : (∀ (A : Type) (op : A → A → A), L197 A op → L730 A op) := fun A op h => c6_730_prove A op (c197_6_prove A op h)
#print axioms c197_730_prove
