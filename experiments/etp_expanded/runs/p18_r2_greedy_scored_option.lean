import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L1324 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y y) x) z))
def L2163 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) (op x z))
def L2166 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) (op y y))
def L2176 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) x) (op w w))
def L2307 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op y z))) y)
def L2686 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op z y)) w)
def L2731 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op z w)) w)
def L4009 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y y)) x)
def L4354 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op z (op w y))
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

theorem c7_2166_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2166 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2166_prove

theorem c2_4009_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4009 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4009_prove

theorem c2_2686_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2686 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2686_prove

theorem c7_2176_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2176 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2176_prove

theorem c2_2163_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2163 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2163_prove

theorem c6_2166_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2166 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2166_prove

theorem c6_2686_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2686 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2686_prove

theorem c2_4354_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4354 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4354_prove

theorem c6_4009_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4009 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4009_prove

theorem c2_2176_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2176 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2176_prove

theorem c6_1324_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1324 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1324_prove

theorem c7_4009_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4009 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4009_prove

theorem c6_2176_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2176 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2176_prove

theorem c7_2686_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2686 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2686_prove

theorem c7_4354_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4354 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4354_prove

theorem c7_2163_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2163 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2163_prove

theorem c2_1324_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1324 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1324_prove

theorem c7_2731_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2731 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2731_prove

theorem c6_2163_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2163 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2163_prove

theorem c7_1324_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1324 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1324_prove

theorem c6_2731_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2731 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2731_prove

theorem c6_4354_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4354 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4354_prove

theorem c2_2731_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2731 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2731_prove

theorem c2_2166_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2166 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2166_prove
