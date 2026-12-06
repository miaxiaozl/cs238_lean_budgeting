import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L58 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z x)))
def L219 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x x)) y)
def L605 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op w z))))
def L1170 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op y y)) w))
def L2352 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z y))) y)
def L3104 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) x) x) z)
def L3787 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op x z))
def L4184 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) z) z)
def L4670 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) y) = (op (op z w) w)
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

theorem c22_605_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L605 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_605_prove

theorem c2352_2_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2352_2_prove

theorem c2_58_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L58 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_58_prove

theorem c2352_58_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L58 A op) := fun A op h => c2_58_prove A op (c2352_2_prove A op h)
#print axioms c2352_58_prove

theorem c2_3787_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3787 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3787_prove

theorem c2352_3787_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L3787 A op) := fun A op h => c2_3787_prove A op (c2352_2_prove A op h)
#print axioms c2352_3787_prove

theorem c2_219_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L219 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_219_prove

theorem c2352_219_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L219 A op) := fun A op h => c2_219_prove A op (c2352_2_prove A op h)
#print axioms c2352_219_prove

theorem c2_3104_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3104 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3104_prove

theorem c2352_3104_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L3104 A op) := fun A op h => c2_3104_prove A op (c2352_2_prove A op h)
#print axioms c2352_3104_prove

theorem c2_1170_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1170 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1170_prove

theorem c2352_1170_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L1170 A op) := fun A op h => c2_1170_prove A op (c2352_2_prove A op h)
#print axioms c2352_1170_prove

theorem c2_4184_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4184 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4184_prove

theorem c2352_4184_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L4184 A op) := fun A op h => c2_4184_prove A op (c2352_2_prove A op h)
#print axioms c2352_4184_prove

theorem c2_605_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L605 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_605_prove

theorem c2352_605_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L605 A op) := fun A op h => c2_605_prove A op (c2352_2_prove A op h)
#print axioms c2352_605_prove

theorem c2_4670_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4670 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4670_prove

theorem c2352_4670_prove : (∀ (A : Type) (op : A → A → A), L2352 A op → L4670 A op) := fun A op h => c2_4670_prove A op (c2352_2_prove A op h)
#print axioms c2352_4670_prove
