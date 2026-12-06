import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L322 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op x x))
def L1419 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) w) u))
def L1794 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z y) y))
def L1997 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op y y))
def L2693 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op z w)) z)
def L2789 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y x)) z)
def L2792 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y y)) y)
def L3141 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) x) x) z)
def L3745 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) (op w z))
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

theorem c1419_6_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1419_6_prove

theorem c6_2789_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2789 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2789_prove

theorem c1419_2789_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L2789 A op) := fun A op h => c6_2789_prove A op (c1419_6_prove A op h)
#print axioms c1419_2789_prove

theorem c6_322_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L322 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_322_prove

theorem c1419_322_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L322 A op) := fun A op h => c6_322_prove A op (c1419_6_prove A op h)
#print axioms c1419_322_prove

theorem c6_2792_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2792 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2792_prove

theorem c1419_2792_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L2792 A op) := fun A op h => c6_2792_prove A op (c1419_6_prove A op h)
#print axioms c1419_2792_prove

theorem c6_1794_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1794 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1794_prove

theorem c1419_1794_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L1794 A op) := fun A op h => c6_1794_prove A op (c1419_6_prove A op h)
#print axioms c1419_1794_prove

theorem c6_3745_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3745 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3745_prove

theorem c1419_3745_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L3745 A op) := fun A op h => c6_3745_prove A op (c1419_6_prove A op h)
#print axioms c1419_3745_prove

theorem c6_1997_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1997 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1997_prove

theorem c1419_1997_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L1997 A op) := fun A op h => c6_1997_prove A op (c1419_6_prove A op h)
#print axioms c1419_1997_prove

theorem c6_2693_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2693 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2693_prove

theorem c1419_2693_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L2693 A op) := fun A op h => c6_2693_prove A op (c1419_6_prove A op h)
#print axioms c1419_2693_prove

theorem c6_3141_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3141 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3141_prove

theorem c1419_3141_prove : (∀ (A : Type) (op : A → A → A), L1419 A op → L3141 A op) := fun A op h => c6_3141_prove A op (c1419_6_prove A op h)
#print axioms c1419_3141_prove
