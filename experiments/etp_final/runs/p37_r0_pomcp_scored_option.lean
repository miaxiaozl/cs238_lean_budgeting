import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L253 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) w)
def L749 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op x z) y)))
def L1341 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) z) y))
def L1702 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op z x) y))
def L1734 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op y z) x))
def L2819 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op z w)) w)
def L3191 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) x) w) w)
def L4039 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w x)) x)
def L4229 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) y) x)
def L4677 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) z) = (op (op y x) z)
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

theorem c253_749_prove : (∀ (A : Type) (op : A → A → A), L253 A op → L749 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p
    have step1 : q = (op (op p (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c253_749_prove

theorem c6_2819_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2819 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2819_prove

theorem c2_1734_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1734 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1734_prove

theorem c253_4039_prove : (∀ (A : Type) (op : A → A → A), L253 A op → L4039 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p
    have step1 : q = (op (op p (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c253_4039_prove

theorem c253_1734_prove : (∀ (A : Type) (op : A → A → A), L253 A op → L1734 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p
    have step1 : q = (op (op p (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c253_1734_prove

theorem c6_4229_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4229 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4229_prove

theorem c253_1341_prove : (∀ (A : Type) (op : A → A → A), L253 A op → L1341 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p
    have step1 : q = (op (op p (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c253_1341_prove

theorem c2_4229_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4229 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4229_prove

theorem c2_1341_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1341 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1341_prove

theorem c253_4677_prove : (∀ (A : Type) (op : A → A → A), L253 A op → L4677 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p
    have step1 : q = (op (op p (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c253_4677_prove

theorem c2_3191_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3191 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3191_prove

theorem c2_2819_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2819 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2819_prove

theorem c6_1734_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1734 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1734_prove

theorem c2_4677_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4677 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4677_prove

theorem c6_4677_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4677 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4677_prove

theorem c2_749_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L749 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_749_prove

theorem c6_3191_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3191 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3191_prove

theorem c253_4229_prove : (∀ (A : Type) (op : A → A → A), L253 A op → L4229 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p
    have step1 : q = (op (op p (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c253_4229_prove

theorem c253_3191_prove : (∀ (A : Type) (op : A → A → A), L253 A op → L3191 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p
    have step1 : q = (op (op p (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c253_3191_prove

theorem c6_1341_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1341 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1341_prove

theorem c253_2819_prove : (∀ (A : Type) (op : A → A → A), L253 A op → L2819 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p p
    have step1 : q = (op (op p (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c253_2819_prove

theorem c2_4039_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4039 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4039_prove

theorem c6_749_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L749 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_749_prove

theorem c6_4039_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4039 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4039_prove
