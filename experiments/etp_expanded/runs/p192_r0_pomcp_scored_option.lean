import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L17 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y y))
def L625 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op (op y z) x)))
def L1265 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y z) y) w))
def L1347 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op y z) w) w))
def L1471 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z (op z z)))
def L2846 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op (op y z) (op w u)) v)
def L3553 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op x z) z))
def L3570 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z y) y))
def L4533 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op y z) z)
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

theorem c2846_6_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) (op p p)) p) := h p p p p p p
    have step1 : q = (op (op (op p p) (op p p)) p) := h p p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2846_6_prove

theorem c6_17_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L17 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_17_prove

theorem c2846_17_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L17 A op) := fun A op h => c6_17_prove A op (c2846_6_prove A op h)
#print axioms c2846_17_prove

theorem c6_4533_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4533 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4533_prove

theorem c2846_4533_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L4533 A op) := fun A op h => c6_4533_prove A op (c2846_6_prove A op h)
#print axioms c2846_4533_prove

theorem c6_1471_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1471 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1471_prove

theorem c2846_1471_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L1471 A op) := fun A op h => c6_1471_prove A op (c2846_6_prove A op h)
#print axioms c2846_1471_prove

theorem c6_3570_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3570 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3570_prove

theorem c2846_3570_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L3570 A op) := fun A op h => c6_3570_prove A op (c2846_6_prove A op h)
#print axioms c2846_3570_prove

theorem c6_1347_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1347 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1347_prove

theorem c2846_1347_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L1347 A op) := fun A op h => c6_1347_prove A op (c2846_6_prove A op h)
#print axioms c2846_1347_prove

theorem c6_1265_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1265 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1265_prove

theorem c2846_1265_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L1265 A op) := fun A op h => c6_1265_prove A op (c2846_6_prove A op h)
#print axioms c2846_1265_prove

theorem c6_3553_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3553 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3553_prove

theorem c2846_3553_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L3553 A op) := fun A op h => c6_3553_prove A op (c2846_6_prove A op h)
#print axioms c2846_3553_prove

theorem c6_625_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L625 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_625_prove

theorem c2846_625_prove : (∀ (A : Type) (op : A → A → A), L2846 A op → L625 A op) := fun A op h => c6_625_prove A op (c2846_6_prove A op h)
#print axioms c2846_625_prove
