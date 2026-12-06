import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L1354 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z x) y) y))
def L1778 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y y) z))
def L1786 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op y w) z))
def L2538 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y x) z)) z)
def L2800 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op y w)) y)
def L3310 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x (op y z)))
def L3448 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op w w)))
def L3841 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op y x))
def L4451 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op (op y z) w)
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

theorem c1786_7_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op (op p p) p)) := h p p p p
    have step1 : q = (op (op p p) (op (op p p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1786_7_prove

theorem c7_3841_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3841 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3841_prove

theorem c1786_3841_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L3841 A op) := fun A op h => c7_3841_prove A op (c1786_7_prove A op h)
#print axioms c1786_3841_prove

theorem c7_3310_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3310 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3310_prove

theorem c1786_3310_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L3310 A op) := fun A op h => c7_3310_prove A op (c1786_7_prove A op h)
#print axioms c1786_3310_prove

theorem c7_2800_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2800 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2800_prove

theorem c1786_2800_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L2800 A op) := fun A op h => c7_2800_prove A op (c1786_7_prove A op h)
#print axioms c1786_2800_prove

theorem c7_1354_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1354 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1354_prove

theorem c1786_1354_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L1354 A op) := fun A op h => c7_1354_prove A op (c1786_7_prove A op h)
#print axioms c1786_1354_prove

theorem c7_2538_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2538 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2538_prove

theorem c1786_2538_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L2538 A op) := fun A op h => c7_2538_prove A op (c1786_7_prove A op h)
#print axioms c1786_2538_prove

theorem c7_3448_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3448 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3448_prove

theorem c1786_3448_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L3448 A op) := fun A op h => c7_3448_prove A op (c1786_7_prove A op h)
#print axioms c1786_3448_prove

theorem c7_4451_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4451 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4451_prove

theorem c1786_4451_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L4451 A op) := fun A op h => c7_4451_prove A op (c1786_7_prove A op h)
#print axioms c1786_4451_prove

theorem c7_1778_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1778 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1778_prove

theorem c1786_1778_prove : (∀ (A : Type) (op : A → A → A), L1786 A op → L1778 A op) := fun A op h => c7_1778_prove A op (c1786_7_prove A op h)
#print axioms c1786_1778_prove
