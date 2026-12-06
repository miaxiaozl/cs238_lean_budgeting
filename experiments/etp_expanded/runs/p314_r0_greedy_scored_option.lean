import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L538 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op x y))))
def L1174 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op y z)) w))
def L1518 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op x (op y x)))
def L2845 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w u)) u)
def L2909 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op x y)) x) x)
def L2974 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) x) y)
def L3516 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op x z) z))
def L3631 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op z w) w))
def L3695 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) (op x y))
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

theorem c1174_6_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p (op p p)) p)) := h p p p p
    have step1 : q = (op p (op (op p (op p p)) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1174_6_prove

theorem c6_3695_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3695 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3695_prove

theorem c1174_3695_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L3695 A op) := fun A op h => c6_3695_prove A op (c1174_6_prove A op h)
#print axioms c1174_3695_prove

theorem c6_3631_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3631 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3631_prove

theorem c1174_3631_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L3631 A op) := fun A op h => c6_3631_prove A op (c1174_6_prove A op h)
#print axioms c1174_3631_prove

theorem c6_3516_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3516 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3516_prove

theorem c1174_3516_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L3516 A op) := fun A op h => c6_3516_prove A op (c1174_6_prove A op h)
#print axioms c1174_3516_prove

theorem c6_2909_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2909 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2909_prove

theorem c1174_2909_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L2909 A op) := fun A op h => c6_2909_prove A op (c1174_6_prove A op h)
#print axioms c1174_2909_prove

theorem c6_1518_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1518 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1518_prove

theorem c1174_1518_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L1518 A op) := fun A op h => c6_1518_prove A op (c1174_6_prove A op h)
#print axioms c1174_1518_prove

theorem c6_2845_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2845 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2845_prove

theorem c1174_2845_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L2845 A op) := fun A op h => c6_2845_prove A op (c1174_6_prove A op h)
#print axioms c1174_2845_prove

theorem c6_538_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L538 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_538_prove

theorem c1174_538_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L538 A op) := fun A op h => c6_538_prove A op (c1174_6_prove A op h)
#print axioms c1174_538_prove

theorem c6_2974_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2974 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2974_prove

theorem c1174_2974_prove : (∀ (A : Type) (op : A → A → A), L1174 A op → L2974 A op) := fun A op h => c6_2974_prove A op (c1174_6_prove A op h)
#print axioms c1174_2974_prove
