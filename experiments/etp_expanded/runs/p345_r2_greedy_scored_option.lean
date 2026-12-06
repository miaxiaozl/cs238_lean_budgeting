import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L992 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z z) (op w w)))
def L1459 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op y (op z z)))
def L1661 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op y z) y))
def L2545 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y y) y)) z)
def L2554 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) y)) x)
def L2823 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w x)) z)
def L2862 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op y x)) x) x)
def L3647 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op w z) u))
def L3927 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op y y)) x)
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

theorem c992_2_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) (op p p))) := h p p p p
    have step1 : q = (op p (op (op p p) (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c992_2_prove

theorem c2_2862_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2862 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2862_prove

theorem c992_2862_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L2862 A op) := fun A op h => c2_2862_prove A op (c992_2_prove A op h)
#print axioms c992_2862_prove

theorem c2_1661_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1661 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1661_prove

theorem c992_1661_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L1661 A op) := fun A op h => c2_1661_prove A op (c992_2_prove A op h)
#print axioms c992_1661_prove

theorem c2_2554_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2554 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2554_prove

theorem c992_2554_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L2554 A op) := fun A op h => c2_2554_prove A op (c992_2_prove A op h)
#print axioms c992_2554_prove

theorem c2_2823_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2823 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2823_prove

theorem c992_2823_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L2823 A op) := fun A op h => c2_2823_prove A op (c992_2_prove A op h)
#print axioms c992_2823_prove

theorem c2_3927_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3927 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3927_prove

theorem c992_3927_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L3927 A op) := fun A op h => c2_3927_prove A op (c992_2_prove A op h)
#print axioms c992_3927_prove

theorem c2_3647_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3647 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3647_prove

theorem c992_3647_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L3647 A op) := fun A op h => c2_3647_prove A op (c992_2_prove A op h)
#print axioms c992_3647_prove

theorem c2_2545_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2545 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2545_prove

theorem c992_2545_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L2545 A op) := fun A op h => c2_2545_prove A op (c992_2_prove A op h)
#print axioms c992_2545_prove

theorem c2_1459_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1459 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1459_prove

theorem c992_1459_prove : (∀ (A : Type) (op : A → A → A), L992 A op → L1459 A op) := fun A op h => c2_1459_prove A op (c992_2_prove A op h)
#print axioms c992_1459_prove
