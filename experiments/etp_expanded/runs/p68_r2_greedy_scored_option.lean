import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L467 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op x (op y y))))
def L498 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z (op w w))))
def L1791 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z x) z))
def L2017 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op y w))
def L2281 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op z z))) x)
def L2344 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op y z))) y)
def L3113 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y x) y) x) y)
def L3679 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y x) (op y z))
def L4071 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x y) x) y)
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

theorem c7_498_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L498 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_498_prove

theorem c2_4071_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4071 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4071_prove

theorem c2_2017_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2017 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2017_prove

theorem c7_3113_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3113 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3113_prove

theorem c2_2344_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2344 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2344_prove

theorem c6_498_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L498 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_498_prove

theorem c6_2017_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2017 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2017_prove

theorem c2_2281_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2281 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2281_prove

theorem c6_4071_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4071 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4071_prove

theorem c2_3113_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3113 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3113_prove

theorem c6_1791_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1791 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1791_prove

theorem c7_4071_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4071 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4071_prove

theorem c6_3113_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3113 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3113_prove

theorem c7_2017_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2017 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2017_prove

theorem c7_2281_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2281 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2281_prove

theorem c7_2344_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2344 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2344_prove

theorem c2_1791_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1791 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1791_prove

theorem c7_3679_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3679 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3679_prove

theorem c6_2344_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2344 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2344_prove

theorem c7_1791_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1791 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1791_prove

theorem c6_3679_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3679 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3679_prove

theorem c6_2281_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2281 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2281_prove

theorem c2_3679_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3679 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3679_prove

theorem c2_498_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L498 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_498_prove
