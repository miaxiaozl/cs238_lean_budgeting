import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L143 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) y))
def L718 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op y y) z)))
def L784 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z z) z)))
def L1306 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op x z) z) w))
def L2063 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) y) (op y x))
def L2255 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op x x))) z)
def L2566 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op y z) w)) u)
def L3469 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op (op y z) z))
def L4419 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op z y) x)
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

theorem c2566_6_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2566_6_prove

theorem c6_4419_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4419 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4419_prove

theorem c2566_4419_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L4419 A op) := fun A op h => c6_4419_prove A op (c2566_6_prove A op h)
#print axioms c2566_4419_prove

theorem c6_3469_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3469 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3469_prove

theorem c2566_3469_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L3469 A op) := fun A op h => c6_3469_prove A op (c2566_6_prove A op h)
#print axioms c2566_3469_prove

theorem c6_718_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L718 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_718_prove

theorem c2566_718_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L718 A op) := fun A op h => c6_718_prove A op (c2566_6_prove A op h)
#print axioms c2566_718_prove

theorem c6_143_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L143 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_143_prove

theorem c2566_143_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L143 A op) := fun A op h => c6_143_prove A op (c2566_6_prove A op h)
#print axioms c2566_143_prove

theorem c6_1306_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1306 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1306_prove

theorem c2566_1306_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L1306 A op) := fun A op h => c6_1306_prove A op (c2566_6_prove A op h)
#print axioms c2566_1306_prove

theorem c6_2255_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2255 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2255_prove

theorem c2566_2255_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L2255 A op) := fun A op h => c6_2255_prove A op (c2566_6_prove A op h)
#print axioms c2566_2255_prove

theorem c6_2063_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2063 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2063_prove

theorem c2566_2063_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L2063 A op) := fun A op h => c6_2063_prove A op (c2566_6_prove A op h)
#print axioms c2566_2063_prove

theorem c6_784_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L784 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_784_prove

theorem c2566_784_prove : (∀ (A : Type) (op : A → A → A), L2566 A op → L784 A op) := fun A op h => c6_784_prove A op (c2566_6_prove A op h)
#print axioms c2566_784_prove
