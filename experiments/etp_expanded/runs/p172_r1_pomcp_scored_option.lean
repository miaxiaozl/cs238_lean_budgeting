import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L1245 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y x) z) y))
def L1635 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op (op y x) y))
def L2006 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z z)) (op w z))
def L2620 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) x)) z)
def L2863 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op y x)) x) y)
def L3054 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x x) x) y) z)
def L3986 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op z w)) w)
def L4079 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op x y) z) w)
def L4220 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z y) w) x)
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

theorem c2006_7_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) (op p p)) := h p p p p
    have step1 : q = (op (op p (op p p)) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2006_7_prove

theorem c7_3054_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3054 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3054_prove

theorem c2006_3054_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L3054 A op) := fun A op h => c7_3054_prove A op (c2006_7_prove A op h)
#print axioms c2006_3054_prove

theorem c7_1245_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1245 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1245_prove

theorem c2006_1245_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L1245 A op) := fun A op h => c7_1245_prove A op (c2006_7_prove A op h)
#print axioms c2006_1245_prove

theorem c7_2863_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2863 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2863_prove

theorem c2006_2863_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L2863 A op) := fun A op h => c7_2863_prove A op (c2006_7_prove A op h)
#print axioms c2006_2863_prove

theorem c7_4220_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4220 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4220_prove

theorem c2006_4220_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L4220 A op) := fun A op h => c7_4220_prove A op (c2006_7_prove A op h)
#print axioms c2006_4220_prove

theorem c7_3986_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3986 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3986_prove

theorem c2006_3986_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L3986 A op) := fun A op h => c7_3986_prove A op (c2006_7_prove A op h)
#print axioms c2006_3986_prove

theorem c7_4079_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4079 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4079_prove

theorem c2006_4079_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L4079 A op) := fun A op h => c7_4079_prove A op (c2006_7_prove A op h)
#print axioms c2006_4079_prove

theorem c7_2620_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2620 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2620_prove

theorem c2006_2620_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L2620 A op) := fun A op h => c7_2620_prove A op (c2006_7_prove A op h)
#print axioms c2006_2620_prove

theorem c7_1635_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1635 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1635_prove

theorem c2006_1635_prove : (∀ (A : Type) (op : A → A → A), L2006 A op → L1635 A op) := fun A op h => c7_1635_prove A op (c2006_7_prove A op h)
#print axioms c2006_1635_prove
