import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L942 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op y z) (op w u)))
def L1233 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op x y) y) z))
def L1805 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op z w) u))
def L1812 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w y) y))
def L1866 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y y)) (op z w))
def L1940 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y y)) (op z w))
def L2403 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op z y))) y)
def L3198 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) y) y) y)
def L4392 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op (op y z) y)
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

theorem c1940_7_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) (op p p)) := h p p p p
    have step1 : q = (op (op p (op p p)) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1940_7_prove

theorem c7_3198_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3198 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3198_prove

theorem c1940_3198_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L3198 A op) := fun A op h => c7_3198_prove A op (c1940_7_prove A op h)
#print axioms c1940_3198_prove

theorem c7_1866_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1866 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1866_prove

theorem c1940_1866_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L1866 A op) := fun A op h => c7_1866_prove A op (c1940_7_prove A op h)
#print axioms c1940_1866_prove

theorem c7_1812_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1812 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1812_prove

theorem c1940_1812_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L1812 A op) := fun A op h => c7_1812_prove A op (c1940_7_prove A op h)
#print axioms c1940_1812_prove

theorem c7_1805_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1805 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1805_prove

theorem c1940_1805_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L1805 A op) := fun A op h => c7_1805_prove A op (c1940_7_prove A op h)
#print axioms c1940_1805_prove

theorem c7_2403_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2403 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2403_prove

theorem c1940_2403_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L2403 A op) := fun A op h => c7_2403_prove A op (c1940_7_prove A op h)
#print axioms c1940_2403_prove

theorem c7_4392_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4392 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4392_prove

theorem c1940_4392_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L4392 A op) := fun A op h => c7_4392_prove A op (c1940_7_prove A op h)
#print axioms c1940_4392_prove

theorem c7_1233_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1233 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1233_prove

theorem c1940_1233_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L1233 A op) := fun A op h => c7_1233_prove A op (c1940_7_prove A op h)
#print axioms c1940_1233_prove

theorem c7_942_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L942 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_942_prove

theorem c1940_942_prove : (∀ (A : Type) (op : A → A → A), L1940 A op → L942 A op) := fun A op h => c7_942_prove A op (c1940_7_prove A op h)
#print axioms c1940_942_prove
