import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L558 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op y x))))
def L932 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) (op y z)))
def L1204 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w y)) z))
def L1723 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op x y) z))
def L2021 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op z z))
def L2151 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) z) (op y w))
def L2563 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y z) w)) y)
def L3075 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x y) y) x) x)
def L4565 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w y) w)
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

theorem c2021_6_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) (op p p)) := h p p p p
    have step1 : q = (op (op p (op p p)) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2021_6_prove

theorem c6_2563_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2563 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2563_prove

theorem c2021_2563_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L2563 A op) := fun A op h => c6_2563_prove A op (c2021_6_prove A op h)
#print axioms c2021_2563_prove

theorem c6_3075_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3075 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3075_prove

theorem c2021_3075_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L3075 A op) := fun A op h => c6_3075_prove A op (c2021_6_prove A op h)
#print axioms c2021_3075_prove

theorem c6_4565_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4565 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4565_prove

theorem c2021_4565_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L4565 A op) := fun A op h => c6_4565_prove A op (c2021_6_prove A op h)
#print axioms c2021_4565_prove

theorem c6_1723_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1723 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1723_prove

theorem c2021_1723_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L1723 A op) := fun A op h => c6_1723_prove A op (c2021_6_prove A op h)
#print axioms c2021_1723_prove

theorem c6_558_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L558 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_558_prove

theorem c2021_558_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L558 A op) := fun A op h => c6_558_prove A op (c2021_6_prove A op h)
#print axioms c2021_558_prove

theorem c6_2151_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2151 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2151_prove

theorem c2021_2151_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L2151 A op) := fun A op h => c6_2151_prove A op (c2021_6_prove A op h)
#print axioms c2021_2151_prove

theorem c6_932_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L932 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_932_prove

theorem c2021_932_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L932 A op) := fun A op h => c6_932_prove A op (c2021_6_prove A op h)
#print axioms c2021_932_prove

theorem c6_1204_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1204 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1204_prove

theorem c2021_1204_prove : (∀ (A : Type) (op : A → A → A), L2021 A op → L1204 A op) := fun A op h => c6_1204_prove A op (c2021_6_prove A op h)
#print axioms c2021_1204_prove
