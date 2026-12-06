import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L102 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x y) y))
def L782 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z z) x)))
def L1092 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op z x)) x))
def L1186 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op z y)) z))
def L2332 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op x y))) z)
def L2976 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z x)) x) w)
def L3564 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op (op y z) w))
def L4227 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) x) z)
def L4646 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op z y) y)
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

theorem c1186_102_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L102 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p (op p p)) p)) := h p p p
    have step1 : q = (op p (op (op p (op p p)) p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1186_102_prove

theorem c1186_2_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p (op p p)) p)) := h p p p
    have step1 : q = (op p (op (op p (op p p)) p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1186_2_prove

theorem c2_3564_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3564 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3564_prove

theorem c1186_3564_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L3564 A op) := fun A op h => c2_3564_prove A op (c1186_2_prove A op h)
#print axioms c1186_3564_prove

theorem c2_4227_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4227 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4227_prove

theorem c1186_4227_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L4227 A op) := fun A op h => c2_4227_prove A op (c1186_2_prove A op h)
#print axioms c1186_4227_prove

theorem c2_1092_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1092 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1092_prove

theorem c1186_1092_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L1092 A op) := fun A op h => c2_1092_prove A op (c1186_2_prove A op h)
#print axioms c1186_1092_prove

theorem c2_782_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L782 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_782_prove

theorem c1186_782_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L782 A op) := fun A op h => c2_782_prove A op (c1186_2_prove A op h)
#print axioms c1186_782_prove

theorem c2_2976_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2976 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2976_prove

theorem c1186_2976_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L2976 A op) := fun A op h => c2_2976_prove A op (c1186_2_prove A op h)
#print axioms c1186_2976_prove

theorem c2_4646_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4646 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4646_prove

theorem c1186_4646_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L4646 A op) := fun A op h => c2_4646_prove A op (c1186_2_prove A op h)
#print axioms c1186_4646_prove

theorem c2_2332_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2332 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2332_prove

theorem c1186_2332_prove : (∀ (A : Type) (op : A → A → A), L1186 A op → L2332 A op) := fun A op h => c2_2332_prove A op (c1186_2_prove A op h)
#print axioms c1186_2332_prove
