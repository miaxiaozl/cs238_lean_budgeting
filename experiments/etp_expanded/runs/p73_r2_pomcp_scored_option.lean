import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L1191 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op z z)) w))
def L1331 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op y y) z) w))
def L1701 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op z x) x))
def L1783 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op y z) w))
def L2491 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y z) w)) w)
def L2557 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y z) y)) w)
def L3003 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z y)) w) y)
def L3220 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) z) z) z)
def L3578 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op (op z w) y))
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

theorem c1331_7_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1331_7_prove

theorem c7_3220_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3220 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3220_prove

theorem c1331_3220_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L3220 A op) := fun A op h => c7_3220_prove A op (c1331_7_prove A op h)
#print axioms c1331_3220_prove

theorem c7_1191_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1191 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1191_prove

theorem c1331_1191_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L1191 A op) := fun A op h => c7_1191_prove A op (c1331_7_prove A op h)
#print axioms c1331_1191_prove

theorem c7_2491_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2491 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2491_prove

theorem c1331_2491_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L2491 A op) := fun A op h => c7_2491_prove A op (c1331_7_prove A op h)
#print axioms c1331_2491_prove

theorem c7_3578_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3578 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3578_prove

theorem c1331_3578_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L3578 A op) := fun A op h => c7_3578_prove A op (c1331_7_prove A op h)
#print axioms c1331_3578_prove

theorem c7_1783_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1783 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1783_prove

theorem c1331_1783_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L1783 A op) := fun A op h => c7_1783_prove A op (c1331_7_prove A op h)
#print axioms c1331_1783_prove

theorem c7_1701_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1701 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1701_prove

theorem c1331_1701_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L1701 A op) := fun A op h => c7_1701_prove A op (c1331_7_prove A op h)
#print axioms c1331_1701_prove

theorem c7_3003_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3003 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3003_prove

theorem c1331_3003_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L3003 A op) := fun A op h => c7_3003_prove A op (c1331_7_prove A op h)
#print axioms c1331_3003_prove

theorem c7_2557_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2557 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2557_prove

theorem c1331_2557_prove : (∀ (A : Type) (op : A → A → A), L1331 A op → L2557 A op) := fun A op h => c7_2557_prove A op (c1331_7_prove A op h)
#print axioms c1331_2557_prove
