import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L244 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) z)
def L327 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op y z))
def L2057 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) x) (op z y))
def L2333 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op x z))) x)
def L2587 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z y) x)) w)
def L2817 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op z w)) y)
def L3251 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) u) u)
def L3329 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op y x)))
def L3617 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z x) y))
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

theorem c244_2333_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L2333 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p
    have step1 : q = (op (op p (op p p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c244_2333_prove

theorem c244_2_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) p) := h p p p
    have step1 : q = (op (op p (op p p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c244_2_prove

theorem c2_3251_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3251 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3251_prove

theorem c244_3251_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L3251 A op) := fun A op h => c2_3251_prove A op (c244_2_prove A op h)
#print axioms c244_3251_prove

theorem c2_327_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L327 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_327_prove

theorem c244_327_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L327 A op) := fun A op h => c2_327_prove A op (c244_2_prove A op h)
#print axioms c244_327_prove

theorem c2_3329_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3329 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3329_prove

theorem c244_3329_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L3329 A op) := fun A op h => c2_3329_prove A op (c244_2_prove A op h)
#print axioms c244_3329_prove

theorem c2_3617_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3617 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3617_prove

theorem c244_3617_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L3617 A op) := fun A op h => c2_3617_prove A op (c244_2_prove A op h)
#print axioms c244_3617_prove

theorem c2_2057_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2057 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2057_prove

theorem c244_2057_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L2057 A op) := fun A op h => c2_2057_prove A op (c244_2_prove A op h)
#print axioms c244_2057_prove

theorem c2_2817_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2817 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2817_prove

theorem c244_2817_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L2817 A op) := fun A op h => c2_2817_prove A op (c244_2_prove A op h)
#print axioms c244_2817_prove

theorem c2_2587_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2587 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2587_prove

theorem c244_2587_prove : (∀ (A : Type) (op : A → A → A), L244 A op → L2587 A op) := fun A op h => c2_2587_prove A op (c244_2_prove A op h)
#print axioms c244_2587_prove
