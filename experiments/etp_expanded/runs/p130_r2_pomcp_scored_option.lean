import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L1069 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y (op z w)) z))
def L2556 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) y)) z)
def L2635 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) w)) z)
def L2874 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y y)) x) z)
def L3164 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) z) y) y)
def L3373 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z (op z w)))
def L4131 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op x y) y) y)
def L4516 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x z) z)
def L4545 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op z y) y)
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

theorem c3164_4131_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L4131 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3164_4131_prove

theorem c3164_2874_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L2874 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3164_2874_prove

theorem c3164_1069_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L1069 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3164_1069_prove

theorem c3164_2556_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L2556 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3164_2556_prove

theorem c3164_4516_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L4516 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3164_4516_prove

theorem c3164_7_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3164_7_prove

theorem c7_3373_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3373 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3373_prove

theorem c3164_3373_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L3373 A op) := fun A op h => c7_3373_prove A op (c3164_7_prove A op h)
#print axioms c3164_3373_prove

theorem c7_4545_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4545 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4545_prove

theorem c3164_4545_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L4545 A op) := fun A op h => c7_4545_prove A op (c3164_7_prove A op h)
#print axioms c3164_4545_prove

theorem c7_2635_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2635 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2635_prove

theorem c3164_2635_prove : (∀ (A : Type) (op : A → A → A), L3164 A op → L2635 A op) := fun A op h => c7_2635_prove A op (c3164_7_prove A op h)
#print axioms c3164_2635_prove
