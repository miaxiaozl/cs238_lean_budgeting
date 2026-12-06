import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L650 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op z x) y)))
def L937 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y z) (op z w)))
def L1372 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) y) z))
def L1546 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op z (op z w)))
def L2388 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op y y))) w)
def L2701 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op x y)) z)
def L2834 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w z)) w)
def L3119 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) y) z) y)
def L4628 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x x) y) = (op (op z w) u)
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

theorem c937_7_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) (op p p))) := h p p p p
    have step1 : q = (op p (op (op p p) (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c937_7_prove

theorem c7_3119_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3119 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3119_prove

theorem c937_3119_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L3119 A op) := fun A op h => c7_3119_prove A op (c937_7_prove A op h)
#print axioms c937_3119_prove

theorem c7_1372_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1372 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1372_prove

theorem c937_1372_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L1372 A op) := fun A op h => c7_1372_prove A op (c937_7_prove A op h)
#print axioms c937_1372_prove

theorem c937_2_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) (op p p))) := h p p p p
    have step1 : q = (op p (op (op p p) (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c937_2_prove

theorem c2_2834_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2834 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2834_prove

theorem c937_2834_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L2834 A op) := fun A op h => c2_2834_prove A op (c937_2_prove A op h)
#print axioms c937_2834_prove

theorem c2_4628_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4628 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4628_prove

theorem c937_4628_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L4628 A op) := fun A op h => c2_4628_prove A op (c937_2_prove A op h)
#print axioms c937_4628_prove

theorem c2_650_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L650 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_650_prove

theorem c937_650_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L650 A op) := fun A op h => c2_650_prove A op (c937_2_prove A op h)
#print axioms c937_650_prove

theorem c2_2388_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2388 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2388_prove

theorem c937_2388_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L2388 A op) := fun A op h => c2_2388_prove A op (c937_2_prove A op h)
#print axioms c937_2388_prove

theorem c2_2701_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2701 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2701_prove

theorem c937_2701_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L2701 A op) := fun A op h => c2_2701_prove A op (c937_2_prove A op h)
#print axioms c937_2701_prove

theorem c2_1546_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1546 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1546_prove

theorem c937_1546_prove : (∀ (A : Type) (op : A → A → A), L937 A op → L1546 A op) := fun A op h => c2_1546_prove A op (c937_2_prove A op h)
#print axioms c937_1546_prove
