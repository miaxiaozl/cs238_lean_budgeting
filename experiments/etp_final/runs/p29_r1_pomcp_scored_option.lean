import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L816 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op y (op z (op (op w u) v)))
def L948 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) (op y y)))
def L1425 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op y (op (op (op z w) u) v))
def L1870 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y z)) (op x w))
def L1974 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z x)) (op w u))
def L2447 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x y) x)) y)
def L3686 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y y) (op x z))
def L3743 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) (op w x))
def L4599 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) y) = (op (op x y) y)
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

theorem c2_1974_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1974 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1974_prove

theorem c2_1425_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1425 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1425_prove

theorem c2_3686_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3686 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3686_prove

theorem c22_3743_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L3743 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_3743_prove

theorem c7_1974_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1974 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1974_prove

theorem c22_1870_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L1870 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_1870_prove

theorem c22_4599_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L4599 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_4599_prove

theorem c7_1425_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1425 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1425_prove

theorem c2_4599_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4599 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4599_prove

theorem c7_4599_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4599 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4599_prove

theorem c22_2447_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L2447 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_2447_prove

theorem c22_1425_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L1425 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_1425_prove

theorem c7_1870_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1870 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1870_prove

theorem c7_816_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L816 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_816_prove

theorem c7_3686_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3686 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3686_prove

theorem c7_3743_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3743 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3743_prove

theorem c7_2447_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2447 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2447_prove

theorem c2_3743_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3743 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3743_prove

theorem c22_1974_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L1974 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_1974_prove

theorem c2_2447_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2447 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2447_prove

theorem c22_816_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L816 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_816_prove

theorem c2_816_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L816 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_816_prove

theorem c2_1870_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1870 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1870_prove

theorem c22_3686_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L3686 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_3686_prove
