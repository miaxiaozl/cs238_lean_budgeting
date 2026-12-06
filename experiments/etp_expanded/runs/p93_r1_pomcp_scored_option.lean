import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L517 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op y (op z y))))
def L1542 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op z (op y w)))
def L1693 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op y x) z))
def L2416 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w x))) y)
def L2920 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x z)) x) y)
def L3722 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) (op x y))
def L3905 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z z)) x)
def L4046 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w y)) z)
def L4066 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) x) y)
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

theorem c1542_6_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p (op p p))) := h p p p p
    have step1 : q = (op (op p p) (op p (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1542_6_prove

theorem c6_2416_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2416 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2416_prove

theorem c1542_2416_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L2416 A op) := fun A op h => c6_2416_prove A op (c1542_6_prove A op h)
#print axioms c1542_2416_prove

theorem c6_4066_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4066 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4066_prove

theorem c1542_4066_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L4066 A op) := fun A op h => c6_4066_prove A op (c1542_6_prove A op h)
#print axioms c1542_4066_prove

theorem c6_517_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L517 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_517_prove

theorem c1542_517_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L517 A op) := fun A op h => c6_517_prove A op (c1542_6_prove A op h)
#print axioms c1542_517_prove

theorem c6_3722_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3722 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3722_prove

theorem c1542_3722_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L3722 A op) := fun A op h => c6_3722_prove A op (c1542_6_prove A op h)
#print axioms c1542_3722_prove

theorem c6_4046_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4046 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4046_prove

theorem c1542_4046_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L4046 A op) := fun A op h => c6_4046_prove A op (c1542_6_prove A op h)
#print axioms c1542_4046_prove

theorem c6_3905_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3905 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3905_prove

theorem c1542_3905_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L3905 A op) := fun A op h => c6_3905_prove A op (c1542_6_prove A op h)
#print axioms c1542_3905_prove

theorem c6_1693_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1693 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1693_prove

theorem c1542_1693_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L1693 A op) := fun A op h => c6_1693_prove A op (c1542_6_prove A op h)
#print axioms c1542_1693_prove

theorem c6_2920_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2920 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2920_prove

theorem c1542_2920_prove : (∀ (A : Type) (op : A → A → A), L1542 A op → L2920 A op) := fun A op h => c6_2920_prove A op (c1542_6_prove A op h)
#print axioms c1542_2920_prove
