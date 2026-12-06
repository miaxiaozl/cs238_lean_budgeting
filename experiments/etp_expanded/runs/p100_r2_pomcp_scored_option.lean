import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L1131 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op z x)) z))
def L1493 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op y (op y z)))
def L1840 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x y)) (op y x))
def L2317 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op z y))) w)
def L2547 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y y) z)) y)
def L2574 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z x) y)) w)
def L2793 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y y)) z)
def L3835 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z z) (op w u))
def L3843 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op y z))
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

theorem c2793_7_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) (op p p)) p) := h p p p
    have step1 : q = (op (op (op p p) (op p p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2793_7_prove

theorem c7_3835_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3835 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3835_prove

theorem c2793_3835_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L3835 A op) := fun A op h => c7_3835_prove A op (c2793_7_prove A op h)
#print axioms c2793_3835_prove

theorem c7_3843_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3843 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3843_prove

theorem c2793_3843_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L3843 A op) := fun A op h => c7_3843_prove A op (c2793_7_prove A op h)
#print axioms c2793_3843_prove

theorem c7_1493_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1493 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1493_prove

theorem c2793_1493_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L1493 A op) := fun A op h => c7_1493_prove A op (c2793_7_prove A op h)
#print axioms c2793_1493_prove

theorem c7_2574_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2574 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2574_prove

theorem c2793_2574_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L2574 A op) := fun A op h => c7_2574_prove A op (c2793_7_prove A op h)
#print axioms c2793_2574_prove

theorem c7_2547_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2547 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2547_prove

theorem c2793_2547_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L2547 A op) := fun A op h => c7_2547_prove A op (c2793_7_prove A op h)
#print axioms c2793_2547_prove

theorem c7_2317_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2317 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2317_prove

theorem c2793_2317_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L2317 A op) := fun A op h => c7_2317_prove A op (c2793_7_prove A op h)
#print axioms c2793_2317_prove

theorem c7_1131_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1131 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1131_prove

theorem c2793_1131_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L1131 A op) := fun A op h => c7_1131_prove A op (c2793_7_prove A op h)
#print axioms c2793_1131_prove

theorem c7_1840_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1840 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1840_prove

theorem c2793_1840_prove : (∀ (A : Type) (op : A → A → A), L2793 A op → L1840 A op) := fun A op h => c7_1840_prove A op (c2793_7_prove A op h)
#print axioms c2793_1840_prove
