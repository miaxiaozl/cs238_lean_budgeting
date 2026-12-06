import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L780 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z y) z)))
def L845 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y y) (op y x)))
def L1015 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) (op u y)))
def L1817 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w z) y))
def L1895 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x y)) (op x y))
def L3501 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op z z) z))
def L3583 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x x) y))
def L4534 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op y z) w)
def L4619 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op z y) y)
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

theorem c780_7_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op (op p p) p))) := h p p p
    have step1 : q = (op p (op p (op (op p p) p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c780_7_prove

theorem c7_4534_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4534 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4534_prove

theorem c780_4534_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L4534 A op) := fun A op h => c7_4534_prove A op (c780_7_prove A op h)
#print axioms c780_4534_prove

theorem c7_3501_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3501 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3501_prove

theorem c780_3501_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L3501 A op) := fun A op h => c7_3501_prove A op (c780_7_prove A op h)
#print axioms c780_3501_prove

theorem c7_3583_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3583 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3583_prove

theorem c780_3583_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L3583 A op) := fun A op h => c7_3583_prove A op (c780_7_prove A op h)
#print axioms c780_3583_prove

theorem c7_845_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L845 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_845_prove

theorem c780_845_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L845 A op) := fun A op h => c7_845_prove A op (c780_7_prove A op h)
#print axioms c780_845_prove

theorem c7_1817_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1817 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1817_prove

theorem c780_1817_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L1817 A op) := fun A op h => c7_1817_prove A op (c780_7_prove A op h)
#print axioms c780_1817_prove

theorem c7_4619_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4619 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4619_prove

theorem c780_4619_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L4619 A op) := fun A op h => c7_4619_prove A op (c780_7_prove A op h)
#print axioms c780_4619_prove

theorem c7_1895_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1895 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1895_prove

theorem c780_1895_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L1895 A op) := fun A op h => c7_1895_prove A op (c780_7_prove A op h)
#print axioms c780_1895_prove

theorem c7_1015_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1015 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1015_prove

theorem c780_1015_prove : (∀ (A : Type) (op : A → A → A), L780 A op → L1015 A op) := fun A op h => c7_1015_prove A op (c780_7_prove A op h)
#print axioms c780_1015_prove
