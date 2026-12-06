import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L544 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op x (op y w))))
def L991 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z z) (op w z)))
def L1259 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) x) y))
def L1399 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z z) w) u))
def L2200 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op y y))
def L3218 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) z) z) x)
def L3892 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op y y)) z)
def L3902 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z y)) y)
def L3918 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op x y)) y)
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

theorem c2200_6_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) (op p p)) := h p p p
    have step1 : q = (op (op (op p p) p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2200_6_prove

theorem c6_1259_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1259 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1259_prove

theorem c2200_1259_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L1259 A op) := fun A op h => c6_1259_prove A op (c2200_6_prove A op h)
#print axioms c2200_1259_prove

theorem c6_3902_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3902 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3902_prove

theorem c2200_3902_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L3902 A op) := fun A op h => c6_3902_prove A op (c2200_6_prove A op h)
#print axioms c2200_3902_prove

theorem c6_544_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L544 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_544_prove

theorem c2200_544_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L544 A op) := fun A op h => c6_544_prove A op (c2200_6_prove A op h)
#print axioms c2200_544_prove

theorem c6_3892_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3892 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3892_prove

theorem c2200_3892_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L3892 A op) := fun A op h => c6_3892_prove A op (c2200_6_prove A op h)
#print axioms c2200_3892_prove

theorem c6_3218_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3218 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3218_prove

theorem c2200_3218_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L3218 A op) := fun A op h => c6_3218_prove A op (c2200_6_prove A op h)
#print axioms c2200_3218_prove

theorem c6_1399_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1399 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1399_prove

theorem c2200_1399_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L1399 A op) := fun A op h => c6_1399_prove A op (c2200_6_prove A op h)
#print axioms c2200_1399_prove

theorem c6_3918_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3918 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3918_prove

theorem c2200_3918_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L3918 A op) := fun A op h => c6_3918_prove A op (c2200_6_prove A op h)
#print axioms c2200_3918_prove

theorem c6_991_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L991 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_991_prove

theorem c2200_991_prove : (∀ (A : Type) (op : A → A → A), L2200 A op → L991 A op) := fun A op h => c6_991_prove A op (c2200_6_prove A op h)
#print axioms c2200_991_prove
