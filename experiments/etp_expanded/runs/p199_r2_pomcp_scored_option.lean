import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L405 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z z) w)
def L1479 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op x (op x y)))
def L1986 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) (op z w))
def L2746 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op y y)) x)
def L2935 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op x z)) w) u)
def L3396 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op x x)))
def L3559 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op y y) y))
def L4259 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) w) z)
def L4277 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op y (op y z))
def L4625 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) y) = (op (op z w) y)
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

theorem c1986_2746_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L2746 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) (op p p)) := h p p p p
    have step1 : q = (op (op p (op p p)) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1986_2746_prove

theorem c1986_7_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) (op p p)) := h p p p p
    have step1 : q = (op (op p (op p p)) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1986_7_prove

theorem c7_4625_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4625 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4625_prove

theorem c1986_4625_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L4625 A op) := fun A op h => c7_4625_prove A op (c1986_7_prove A op h)
#print axioms c1986_4625_prove

theorem c7_2935_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2935 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2935_prove

theorem c1986_2935_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L2935 A op) := fun A op h => c7_2935_prove A op (c1986_7_prove A op h)
#print axioms c1986_2935_prove

theorem c7_3559_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3559 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3559_prove

theorem c1986_3559_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L3559 A op) := fun A op h => c7_3559_prove A op (c1986_7_prove A op h)
#print axioms c1986_3559_prove

theorem c7_4259_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4259 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4259_prove

theorem c1986_4259_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L4259 A op) := fun A op h => c7_4259_prove A op (c1986_7_prove A op h)
#print axioms c1986_4259_prove

theorem c7_1479_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1479 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1479_prove

theorem c1986_1479_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L1479 A op) := fun A op h => c7_1479_prove A op (c1986_7_prove A op h)
#print axioms c1986_1479_prove

theorem c7_4277_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4277 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4277_prove

theorem c1986_4277_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L4277 A op) := fun A op h => c7_4277_prove A op (c1986_7_prove A op h)
#print axioms c1986_4277_prove

theorem c7_3396_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3396 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3396_prove

theorem c1986_3396_prove : (∀ (A : Type) (op : A → A → A), L1986 A op → L3396 A op) := fun A op h => c7_3396_prove A op (c1986_7_prove A op h)
#print axioms c1986_3396_prove
