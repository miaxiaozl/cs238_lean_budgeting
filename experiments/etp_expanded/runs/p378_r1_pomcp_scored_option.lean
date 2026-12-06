import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L213 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y y)) z)
def L679 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op (op y y) x)))
def L1632 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op (op x y) y))
def L1801 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op z w) x))
def L2228 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op w y))
def L2641 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) u)) w)
def L2663 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op x y)) y)
def L4263 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) u) y)
def L4454 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z x) z)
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

theorem c2641_7_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2641_7_prove

theorem c7_1632_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1632 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1632_prove

theorem c2641_1632_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L1632 A op) := fun A op h => c7_1632_prove A op (c2641_7_prove A op h)
#print axioms c2641_1632_prove

theorem c7_4263_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4263 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4263_prove

theorem c2641_4263_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L4263 A op) := fun A op h => c7_4263_prove A op (c2641_7_prove A op h)
#print axioms c2641_4263_prove

theorem c7_2663_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2663 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2663_prove

theorem c2641_2663_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L2663 A op) := fun A op h => c7_2663_prove A op (c2641_7_prove A op h)
#print axioms c2641_2663_prove

theorem c7_1801_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1801 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1801_prove

theorem c2641_1801_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L1801 A op) := fun A op h => c7_1801_prove A op (c2641_7_prove A op h)
#print axioms c2641_1801_prove

theorem c7_2228_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2228 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2228_prove

theorem c2641_2228_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L2228 A op) := fun A op h => c7_2228_prove A op (c2641_7_prove A op h)
#print axioms c2641_2228_prove

theorem c7_213_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L213 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_213_prove

theorem c2641_213_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L213 A op) := fun A op h => c7_213_prove A op (c2641_7_prove A op h)
#print axioms c2641_213_prove

theorem c7_4454_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4454 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4454_prove

theorem c2641_4454_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L4454 A op) := fun A op h => c7_4454_prove A op (c2641_7_prove A op h)
#print axioms c2641_4454_prove

theorem c7_679_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L679 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_679_prove

theorem c2641_679_prove : (∀ (A : Type) (op : A → A → A), L2641 A op → L679 A op) := fun A op h => c7_679_prove A op (c2641_7_prove A op h)
#print axioms c2641_679_prove
