import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L740 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op x x) x)))
def L1017 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) (op u w)))
def L2014 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op y x))
def L2160 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y y) z) (op w u))
def L3224 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) z) w) z)
def L3434 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op x u)))
def L3963 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op y x)) z)
def L4205 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z x) w) z)
def L4645 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op z y) x)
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

theorem c2160_7_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) (op p p)) := h p p p p p
    have step1 : q = (op (op (op p p) p) (op p p)) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2160_7_prove

theorem c7_740_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L740 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_740_prove

theorem c2160_740_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L740 A op) := fun A op h => c7_740_prove A op (c2160_7_prove A op h)
#print axioms c2160_740_prove

theorem c7_2014_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2014 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2014_prove

theorem c2160_2014_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L2014 A op) := fun A op h => c7_2014_prove A op (c2160_7_prove A op h)
#print axioms c2160_2014_prove

theorem c7_4205_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4205 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4205_prove

theorem c2160_4205_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L4205 A op) := fun A op h => c7_4205_prove A op (c2160_7_prove A op h)
#print axioms c2160_4205_prove

theorem c7_4645_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4645 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4645_prove

theorem c2160_4645_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L4645 A op) := fun A op h => c7_4645_prove A op (c2160_7_prove A op h)
#print axioms c2160_4645_prove

theorem c7_3224_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3224 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3224_prove

theorem c2160_3224_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L3224 A op) := fun A op h => c7_3224_prove A op (c2160_7_prove A op h)
#print axioms c2160_3224_prove

theorem c7_1017_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1017 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1017_prove

theorem c2160_1017_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L1017 A op) := fun A op h => c7_1017_prove A op (c2160_7_prove A op h)
#print axioms c2160_1017_prove

theorem c7_3963_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3963 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3963_prove

theorem c2160_3963_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L3963 A op) := fun A op h => c7_3963_prove A op (c2160_7_prove A op h)
#print axioms c2160_3963_prove

theorem c7_3434_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3434 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3434_prove

theorem c2160_3434_prove : (∀ (A : Type) (op : A → A → A), L2160 A op → L3434 A op) := fun A op h => c7_3434_prove A op (c2160_7_prove A op h)
#print axioms c2160_3434_prove
