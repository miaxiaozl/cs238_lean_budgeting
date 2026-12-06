import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L1442 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op x (op x y)))
def L1465 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z (op y x)))
def L1549 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op z (op w z)))
def L2615 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z z) w)) z)
def L3194 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) y) x) y)
def L3331 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op y z)))
def L4168 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op y y) y) y)
def L4265 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) u) w)
def L4526 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op y x) w)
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

theorem c1549_7_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p (op p p))) := h p p p p
    have step1 : q = (op (op p p) (op p (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1549_7_prove

theorem c7_1465_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1465 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1465_prove

theorem c1549_1465_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L1465 A op) := fun A op h => c7_1465_prove A op (c1549_7_prove A op h)
#print axioms c1549_1465_prove

theorem c7_1442_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1442 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1442_prove

theorem c1549_1442_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L1442 A op) := fun A op h => c7_1442_prove A op (c1549_7_prove A op h)
#print axioms c1549_1442_prove

theorem c7_4526_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4526 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4526_prove

theorem c1549_4526_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L4526 A op) := fun A op h => c7_4526_prove A op (c1549_7_prove A op h)
#print axioms c1549_4526_prove

theorem c7_4265_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4265 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4265_prove

theorem c1549_4265_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L4265 A op) := fun A op h => c7_4265_prove A op (c1549_7_prove A op h)
#print axioms c1549_4265_prove

theorem c7_3331_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3331 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3331_prove

theorem c1549_3331_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L3331 A op) := fun A op h => c7_3331_prove A op (c1549_7_prove A op h)
#print axioms c1549_3331_prove

theorem c7_3194_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3194 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3194_prove

theorem c1549_3194_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L3194 A op) := fun A op h => c7_3194_prove A op (c1549_7_prove A op h)
#print axioms c1549_3194_prove

theorem c7_4168_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4168 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4168_prove

theorem c1549_4168_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L4168 A op) := fun A op h => c7_4168_prove A op (c1549_7_prove A op h)
#print axioms c1549_4168_prove

theorem c7_2615_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2615 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2615_prove

theorem c1549_2615_prove : (∀ (A : Type) (op : A → A → A), L1549 A op → L2615 A op) := fun A op h => c7_2615_prove A op (c1549_7_prove A op h)
#print axioms c1549_2615_prove
