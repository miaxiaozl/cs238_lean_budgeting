import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L35 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) y)
def L150 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) u))
def L568 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y (op w z))))
def L744 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op x y) x)))
def L2007 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z z)) (op w w))
def L2168 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) x) (op y w))
def L2529 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op x z) w)) u)
def L3199 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) y) y) z)
def L4401 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op x z) x)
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

theorem c150_6_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) p)) := h p p p p p
    have step1 : q = (op p (op (op p p) p)) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c150_6_prove

theorem c6_2168_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2168 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2168_prove

theorem c150_2168_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L2168 A op) := fun A op h => c6_2168_prove A op (c150_6_prove A op h)
#print axioms c150_2168_prove

theorem c6_4401_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4401 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4401_prove

theorem c150_4401_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L4401 A op) := fun A op h => c6_4401_prove A op (c150_6_prove A op h)
#print axioms c150_4401_prove

theorem c6_744_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L744 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_744_prove

theorem c150_744_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L744 A op) := fun A op h => c6_744_prove A op (c150_6_prove A op h)
#print axioms c150_744_prove

theorem c6_35_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L35 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_35_prove

theorem c150_35_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L35 A op) := fun A op h => c6_35_prove A op (c150_6_prove A op h)
#print axioms c150_35_prove

theorem c6_2007_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2007 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2007_prove

theorem c150_2007_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L2007 A op) := fun A op h => c6_2007_prove A op (c150_6_prove A op h)
#print axioms c150_2007_prove

theorem c6_2529_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2529 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2529_prove

theorem c150_2529_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L2529 A op) := fun A op h => c6_2529_prove A op (c150_6_prove A op h)
#print axioms c150_2529_prove

theorem c6_3199_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3199 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3199_prove

theorem c150_3199_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L3199 A op) := fun A op h => c6_3199_prove A op (c150_6_prove A op h)
#print axioms c150_3199_prove

theorem c6_568_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L568 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_568_prove

theorem c150_568_prove : (∀ (A : Type) (op : A → A → A), L150 A op → L568 A op) := fun A op h => c6_568_prove A op (c150_6_prove A op h)
#print axioms c150_568_prove
