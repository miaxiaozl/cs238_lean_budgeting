import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L71 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z w)))
def L1078 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op x z)) x))
def L1151 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x y)) y))
def L1438 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y (op z y)))
def L1994 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op x z))
def L3477 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op x z) x))
def L3599 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y x) x))
def L3972 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z x)) y)
def L4126 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op x x) z) w)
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

theorem c7_71_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L71 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_71_prove

theorem c6_4126_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4126 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4126_prove

theorem c2_3972_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3972 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3972_prove

theorem c7_1078_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1078 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1078_prove

theorem c7_3972_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3972 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3972_prove

theorem c6_3477_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3477 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3477_prove

theorem c7_3599_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3599 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3599_prove

theorem c2_3477_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3477 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3477_prove

theorem c2_3599_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3599 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3599_prove

theorem c7_1151_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1151 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1151_prove

theorem c2_1438_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1438 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1438_prove

theorem c2_4126_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4126 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4126_prove

theorem c6_3972_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3972 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3972_prove

theorem c2_1151_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1151 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1151_prove

theorem c6_1151_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1151 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1151_prove

theorem c2_71_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L71 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_71_prove

theorem c6_1438_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1438 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1438_prove

theorem c7_3477_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3477 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3477_prove

theorem c7_1438_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1438 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1438_prove

theorem c6_3599_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3599 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3599_prove

theorem c7_4126_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4126 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4126_prove

theorem c2_1078_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1078 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1078_prove

theorem c6_71_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L71 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_71_prove

theorem c6_1078_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1078 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1078_prove
