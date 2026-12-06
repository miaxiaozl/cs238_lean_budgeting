import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L18 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y z))
def L243 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) y)
def L284 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) y) y)
def L615 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op (op x x) y)))
def L1367 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) x) y))
def L1515 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op x (op x x)))
def L3134 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) z) w) x)
def L3456 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op (op x x) x))
def L3620 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z y) x))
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

theorem c7_3620_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3620 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3620_prove

theorem c6_18_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L18 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_18_prove

theorem c6_615_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L615 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_615_prove

theorem c7_284_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L284 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_284_prove

theorem c6_1515_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1515 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1515_prove

theorem c2_3620_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3620 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3620_prove

theorem c2_615_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L615 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_615_prove

theorem c6_243_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L243 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_243_prove

theorem c2_18_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L18 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_18_prove

theorem c6_284_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L284 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_284_prove

theorem c2_3134_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3134 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3134_prove

theorem c7_18_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L18 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_18_prove

theorem c2_284_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L284 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_284_prove

theorem c7_615_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L615 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_615_prove

theorem c7_243_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L243 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_243_prove

theorem c7_1515_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1515 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1515_prove

theorem c6_3134_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3134 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3134_prove

theorem c7_3456_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3456 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3456_prove

theorem c2_1515_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1515 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1515_prove

theorem c7_3134_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3134 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3134_prove

theorem c2_3456_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3456 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3456_prove

theorem c2_243_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L243 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_243_prove

theorem c6_3456_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3456 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3456_prove

theorem c6_3620_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3620 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3620_prove
