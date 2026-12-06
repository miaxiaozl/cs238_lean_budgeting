import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L33 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) z)
def L100 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x x) y))
def L1450 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op x (op z w)))
def L2347 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z x))) x)
def L2348 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z x))) y)
def L2411 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op z w))) y)
def L3692 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y y) (op z z))
def L3858 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) (op u z))
def L4107 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op y z) y) w)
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

theorem c33_100_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L100 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p
    have step1 : q = (op (op p p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c33_100_prove

theorem c33_2348_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L2348 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p
    have step1 : q = (op (op p p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c33_2348_prove

theorem c33_4_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L4 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p
    have step1 : q = (op (op p p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c33_4_prove

theorem c4_1450_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1450 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op x (op z w))))) (Eq.symm (h x y)))))
#print axioms c4_1450_prove

theorem c33_1450_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L1450 A op) := fun A op h => c4_1450_prove A op (c33_4_prove A op h)
#print axioms c33_1450_prove

theorem c33_6_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p
    have step1 : q = (op (op p p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c33_6_prove

theorem c33_2_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p
    have step1 : q = (op (op p p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c33_2_prove

theorem c6_2411_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2411 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2411_prove

theorem c33_2411_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L2411 A op) := fun A op h => c6_2411_prove A op (c33_6_prove A op h)
#print axioms c33_2411_prove

theorem c6_2347_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2347 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2347_prove

theorem c33_2347_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L2347 A op) := fun A op h => c6_2347_prove A op (c33_6_prove A op h)
#print axioms c33_2347_prove

theorem c6_4107_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4107 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4107_prove

theorem c33_4107_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L4107 A op) := fun A op h => c6_4107_prove A op (c33_6_prove A op h)
#print axioms c33_4107_prove

theorem c6_3692_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3692 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3692_prove

theorem c33_3692_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L3692 A op) := fun A op h => c6_3692_prove A op (c33_6_prove A op h)
#print axioms c33_3692_prove

theorem c6_3858_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3858 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3858_prove

theorem c33_3858_prove : (∀ (A : Type) (op : A → A → A), L33 A op → L3858 A op) := fun A op h => c6_3858_prove A op (c33_6_prove A op h)
#print axioms c33_3858_prove
