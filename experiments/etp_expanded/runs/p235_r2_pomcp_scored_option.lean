import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L261 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) x) y)
def L566 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y (op w x))))
def L1357 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z x) z) x))
def L1696 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op y y) z))
def L2108 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) (op x y))
def L3006 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z y)) w) u)
def L3031 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) y) z)
def L3697 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) (op x w))
def L3990 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op x x)) z)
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

theorem c3006_7_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p (op p p)) p) p) := h p p p p p
    have step1 : q = (op (op (op p (op p p)) p) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3006_7_prove

theorem c7_3697_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3697 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3697_prove

theorem c3006_3697_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L3697 A op) := fun A op h => c7_3697_prove A op (c3006_7_prove A op h)
#print axioms c3006_3697_prove

theorem c7_566_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L566 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_566_prove

theorem c3006_566_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L566 A op) := fun A op h => c7_566_prove A op (c3006_7_prove A op h)
#print axioms c3006_566_prove

theorem c7_1357_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1357 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1357_prove

theorem c3006_1357_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L1357 A op) := fun A op h => c7_1357_prove A op (c3006_7_prove A op h)
#print axioms c3006_1357_prove

theorem c7_3990_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3990 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3990_prove

theorem c3006_3990_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L3990 A op) := fun A op h => c7_3990_prove A op (c3006_7_prove A op h)
#print axioms c3006_3990_prove

theorem c7_1696_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1696 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1696_prove

theorem c3006_1696_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L1696 A op) := fun A op h => c7_1696_prove A op (c3006_7_prove A op h)
#print axioms c3006_1696_prove

theorem c7_2108_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2108 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2108_prove

theorem c3006_2108_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L2108 A op) := fun A op h => c7_2108_prove A op (c3006_7_prove A op h)
#print axioms c3006_2108_prove

theorem c7_3031_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3031 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3031_prove

theorem c3006_3031_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L3031 A op) := fun A op h => c7_3031_prove A op (c3006_7_prove A op h)
#print axioms c3006_3031_prove

theorem c7_261_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L261 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_261_prove

theorem c3006_261_prove : (∀ (A : Type) (op : A → A → A), L3006 A op → L261 A op) := fun A op h => c7_261_prove A op (c3006_7_prove A op h)
#print axioms c3006_261_prove
