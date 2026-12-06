import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L440 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op y (op y y))))
def L547 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op z z))))
def L975 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z y) (op w w)))
def L1829 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w u) w))
def L1936 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y y)) (op y z))
def L2251 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x (op y z))) z)
def L2879 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y y)) z) y)
def L3375 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z (op w y)))
def L3702 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) (op z x))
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

theorem c1936_7_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) (op p p)) := h p p p
    have step1 : q = (op (op p (op p p)) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1936_7_prove

theorem c7_3375_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3375 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3375_prove

theorem c1936_3375_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L3375 A op) := fun A op h => c7_3375_prove A op (c1936_7_prove A op h)
#print axioms c1936_3375_prove

theorem c7_3702_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3702 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3702_prove

theorem c1936_3702_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L3702 A op) := fun A op h => c7_3702_prove A op (c1936_7_prove A op h)
#print axioms c1936_3702_prove

theorem c7_2879_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2879 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2879_prove

theorem c1936_2879_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L2879 A op) := fun A op h => c7_2879_prove A op (c1936_7_prove A op h)
#print axioms c1936_2879_prove

theorem c7_1829_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1829 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1829_prove

theorem c1936_1829_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L1829 A op) := fun A op h => c7_1829_prove A op (c1936_7_prove A op h)
#print axioms c1936_1829_prove

theorem c7_547_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L547 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_547_prove

theorem c1936_547_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L547 A op) := fun A op h => c7_547_prove A op (c1936_7_prove A op h)
#print axioms c1936_547_prove

theorem c7_2251_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2251 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2251_prove

theorem c1936_2251_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L2251 A op) := fun A op h => c7_2251_prove A op (c1936_7_prove A op h)
#print axioms c1936_2251_prove

theorem c7_440_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L440 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_440_prove

theorem c1936_440_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L440 A op) := fun A op h => c7_440_prove A op (c1936_7_prove A op h)
#print axioms c1936_440_prove

theorem c7_975_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L975 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_975_prove

theorem c1936_975_prove : (∀ (A : Type) (op : A → A → A), L1936 A op → L975 A op) := fun A op h => c7_975_prove A op (c1936_7_prove A op h)
#print axioms c1936_975_prove
