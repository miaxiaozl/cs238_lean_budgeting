import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L126 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y x) z))
def L537 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op x x))))
def L897 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op z x)))
def L1359 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z x) z) z))
def L1598 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op z (op w x)))
def L2202 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) z) (op y w))
def L2328 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y (op x x))) y)
def L3551 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op x z) x))
def L4355 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op z (op w w))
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

theorem c2202_2_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) (op p p)) := h p p p p
    have step1 : q = (op (op (op p p) p) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2202_2_prove

theorem c2_2328_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2328 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2328_prove

theorem c2202_2328_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L2328 A op) := fun A op h => c2_2328_prove A op (c2202_2_prove A op h)
#print axioms c2202_2328_prove

theorem c2_126_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L126 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_126_prove

theorem c2202_126_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L126 A op) := fun A op h => c2_126_prove A op (c2202_2_prove A op h)
#print axioms c2202_126_prove

theorem c2_3551_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3551 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3551_prove

theorem c2202_3551_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L3551 A op) := fun A op h => c2_3551_prove A op (c2202_2_prove A op h)
#print axioms c2202_3551_prove

theorem c2_897_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L897 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_897_prove

theorem c2202_897_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L897 A op) := fun A op h => c2_897_prove A op (c2202_2_prove A op h)
#print axioms c2202_897_prove

theorem c2_537_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L537 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_537_prove

theorem c2202_537_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L537 A op) := fun A op h => c2_537_prove A op (c2202_2_prove A op h)
#print axioms c2202_537_prove

theorem c2_1359_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1359 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1359_prove

theorem c2202_1359_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L1359 A op) := fun A op h => c2_1359_prove A op (c2202_2_prove A op h)
#print axioms c2202_1359_prove

theorem c2_1598_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1598 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1598_prove

theorem c2202_1598_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L1598 A op) := fun A op h => c2_1598_prove A op (c2202_2_prove A op h)
#print axioms c2202_1598_prove

theorem c2_4355_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4355 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4355_prove

theorem c2202_4355_prove : (∀ (A : Type) (op : A → A → A), L2202 A op → L4355 A op) := fun A op h => c2_4355_prove A op (c2202_2_prove A op h)
#print axioms c2202_4355_prove
