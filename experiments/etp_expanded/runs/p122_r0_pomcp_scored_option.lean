import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L236 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) z)
def L375 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x x) y)
def L386 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y x) z)
def L1609 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op y y)))
def L1760 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op x y) y))
def L1768 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op x w) y))
def L2242 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x (op x y))) z)
def L2369 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op x y))) y)
def L3833 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z z) (op w z))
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

theorem c236_6_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p
    have step1 : q = (op (op p (op p p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c236_6_prove

theorem c6_1609_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1609 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1609_prove

theorem c236_1609_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L1609 A op) := fun A op h => c6_1609_prove A op (c236_6_prove A op h)
#print axioms c236_1609_prove

theorem c6_2242_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2242 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2242_prove

theorem c236_2242_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L2242 A op) := fun A op h => c6_2242_prove A op (c236_6_prove A op h)
#print axioms c236_2242_prove

theorem c6_375_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L375 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_375_prove

theorem c236_375_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L375 A op) := fun A op h => c6_375_prove A op (c236_6_prove A op h)
#print axioms c236_375_prove

theorem c6_2369_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2369 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2369_prove

theorem c236_2369_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L2369 A op) := fun A op h => c6_2369_prove A op (c236_6_prove A op h)
#print axioms c236_2369_prove

theorem c6_386_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L386 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_386_prove

theorem c236_386_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L386 A op) := fun A op h => c6_386_prove A op (c236_6_prove A op h)
#print axioms c236_386_prove

theorem c6_3833_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3833 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3833_prove

theorem c236_3833_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L3833 A op) := fun A op h => c6_3833_prove A op (c236_6_prove A op h)
#print axioms c236_3833_prove

theorem c6_1760_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1760 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1760_prove

theorem c236_1760_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L1760 A op) := fun A op h => c6_1760_prove A op (c236_6_prove A op h)
#print axioms c236_1760_prove

theorem c6_1768_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1768 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1768_prove

theorem c236_1768_prove : (∀ (A : Type) (op : A → A → A), L236 A op → L1768 A op) := fun A op h => c6_1768_prove A op (c236_6_prove A op h)
#print axioms c236_1768_prove
