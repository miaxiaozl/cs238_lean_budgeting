import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L63 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op x y)))
def L1428 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op x (op y x)))
def L1563 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op x (op z w)))
def L1947 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op y z))
def L2343 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op y z))) x)
def L2407 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op z z))) y)
def L2734 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op x x)) y)
def L2961 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) y) y)
def L4147 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) z) z)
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

theorem c6_63_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L63 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_63_prove

theorem c2_1563_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1563 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1563_prove

theorem c2_2961_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2961 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2961_prove

theorem c6_2343_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2343 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2343_prove

theorem c2_4147_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4147 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4147_prove

theorem c7_63_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L63 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_63_prove

theorem c7_2961_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2961 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2961_prove

theorem c2_2407_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2407 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2407_prove

theorem c7_1563_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1563 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1563_prove

theorem c2_2343_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2343 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2343_prove

theorem c7_1428_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1428 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1428_prove

theorem c6_1563_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1563 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1563_prove

theorem c7_2343_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2343 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2343_prove

theorem c6_2961_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2961 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2961_prove

theorem c6_2407_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2407 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2407_prove

theorem c6_4147_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4147 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4147_prove

theorem c2_1428_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1428 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1428_prove

theorem c6_1947_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1947 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1947_prove

theorem c7_4147_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4147 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4147_prove

theorem c6_1428_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1428 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1428_prove

theorem c7_1947_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1947 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1947_prove

theorem c7_2407_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2407 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2407_prove

theorem c2_1947_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1947 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1947_prove

theorem c2_63_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L63 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_63_prove
