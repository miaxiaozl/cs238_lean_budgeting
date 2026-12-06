import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L230 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y x)) z)
def L384 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y x) x)
def L599 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op z y))))
def L825 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x y) (op y x)))
def L2155 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) z) (op z w))
def L3518 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op (op y x) x))
def L3545 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op x x) x))
def L3579 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op (op z w) z))
def L3751 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y x) (op y x))
def L4531 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op y z) x)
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

theorem c2155_7_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) (op p p)) := h p p p p
    have step1 : q = (op (op (op p p) p) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2155_7_prove

theorem c7_825_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L825 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_825_prove

theorem c2155_825_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L825 A op) := fun A op h => c7_825_prove A op (c2155_7_prove A op h)
#print axioms c2155_825_prove

theorem c7_3579_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3579 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3579_prove

theorem c2155_3579_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L3579 A op) := fun A op h => c7_3579_prove A op (c2155_7_prove A op h)
#print axioms c2155_3579_prove

theorem c7_4531_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4531 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4531_prove

theorem c2155_4531_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L4531 A op) := fun A op h => c7_4531_prove A op (c2155_7_prove A op h)
#print axioms c2155_4531_prove

theorem c7_3518_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3518 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3518_prove

theorem c2155_3518_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L3518 A op) := fun A op h => c7_3518_prove A op (c2155_7_prove A op h)
#print axioms c2155_3518_prove

theorem c7_230_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L230 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_230_prove

theorem c2155_230_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L230 A op) := fun A op h => c7_230_prove A op (c2155_7_prove A op h)
#print axioms c2155_230_prove

theorem c7_3545_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3545 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3545_prove

theorem c2155_3545_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L3545 A op) := fun A op h => c7_3545_prove A op (c2155_7_prove A op h)
#print axioms c2155_3545_prove

theorem c7_599_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L599 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_599_prove

theorem c2155_599_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L599 A op) := fun A op h => c7_599_prove A op (c2155_7_prove A op h)
#print axioms c2155_599_prove

theorem c7_3751_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3751 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3751_prove

theorem c2155_3751_prove : (∀ (A : Type) (op : A → A → A), L2155 A op → L3751 A op) := fun A op h => c7_3751_prove A op (c2155_7_prove A op h)
#print axioms c2155_3751_prove
