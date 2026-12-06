import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L376 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x x) z)
def L1321 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op y x) z) w))
def L1951 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op z z))
def L2093 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) x) (op z x))
def L2198 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) z) (op x w))
def L2489 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y z) w)) y)
def L3408 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y (op w x)))
def L3748 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y x) (op x x))
def L4175 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) x) y)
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

theorem c1321_7_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op v0 v2) v0) v0)))) (Eq.symm (h (op (op (op (op (op v0 v2) v0) v1) v0) v0) v2 v0 v0)))
  exact (Eq.symm (derived1 y z x))
#print axioms c1321_7_prove

theorem c7_3408_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3408 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3408_prove

theorem c1321_3408_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L3408 A op) := fun A op h => c7_3408_prove A op (c1321_7_prove A op h)
#print axioms c1321_3408_prove

theorem c7_4175_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4175 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4175_prove

theorem c1321_4175_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L4175 A op) := fun A op h => c7_4175_prove A op (c1321_7_prove A op h)
#print axioms c1321_4175_prove

theorem c7_2489_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2489 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2489_prove

theorem c1321_2489_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L2489 A op) := fun A op h => c7_2489_prove A op (c1321_7_prove A op h)
#print axioms c1321_2489_prove

theorem c7_2198_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2198 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2198_prove

theorem c1321_2198_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L2198 A op) := fun A op h => c7_2198_prove A op (c1321_7_prove A op h)
#print axioms c1321_2198_prove

theorem c7_376_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L376 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_376_prove

theorem c1321_376_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L376 A op) := fun A op h => c7_376_prove A op (c1321_7_prove A op h)
#print axioms c1321_376_prove

theorem c7_3748_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3748 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3748_prove

theorem c1321_3748_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L3748 A op) := fun A op h => c7_3748_prove A op (c1321_7_prove A op h)
#print axioms c1321_3748_prove

theorem c7_1951_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1951 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1951_prove

theorem c1321_1951_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L1951 A op) := fun A op h => c7_1951_prove A op (c1321_7_prove A op h)
#print axioms c1321_1951_prove

theorem c7_2093_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2093 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2093_prove

theorem c1321_2093_prove : (∀ (A : Type) (op : A → A → A), L1321 A op → L2093 A op) := fun A op h => c7_2093_prove A op (c1321_7_prove A op h)
#print axioms c1321_2093_prove
