import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L98 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w u)))
def L811 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w u) x)))
def L1582 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op y (op w y)))
def L1617 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op z u)))
def L1763 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op x z) x))
def L2175 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) x) (op w z))
def L2988 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z x)) w) w)
def L3707 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) (op w y))
def L4287 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op x (op z y))
def L4492 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op z x) w)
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

theorem c1582_2_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p (op p p))) := h p p p p
    have step1 : q = (op (op p p) (op p (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1582_2_prove

theorem c2_811_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L811 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_811_prove

theorem c1582_811_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L811 A op) := fun A op h => c2_811_prove A op (c1582_2_prove A op h)
#print axioms c1582_811_prove

theorem c2_2175_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2175 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2175_prove

theorem c1582_2175_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L2175 A op) := fun A op h => c2_2175_prove A op (c1582_2_prove A op h)
#print axioms c1582_2175_prove

theorem c2_1763_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1763 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1763_prove

theorem c1582_1763_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L1763 A op) := fun A op h => c2_1763_prove A op (c1582_2_prove A op h)
#print axioms c1582_1763_prove

theorem c2_3707_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3707 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3707_prove

theorem c1582_3707_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L3707 A op) := fun A op h => c2_3707_prove A op (c1582_2_prove A op h)
#print axioms c1582_3707_prove

theorem c2_4287_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4287 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4287_prove

theorem c1582_4287_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L4287 A op) := fun A op h => c2_4287_prove A op (c1582_2_prove A op h)
#print axioms c1582_4287_prove

theorem c2_1617_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1617 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1617_prove

theorem c1582_1617_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L1617 A op) := fun A op h => c2_1617_prove A op (c1582_2_prove A op h)
#print axioms c1582_1617_prove

theorem c2_2988_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2988 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2988_prove

theorem c1582_2988_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L2988 A op) := fun A op h => c2_2988_prove A op (c1582_2_prove A op h)
#print axioms c1582_2988_prove

theorem c2_4492_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4492 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4492_prove

theorem c1582_4492_prove : (∀ (A : Type) (op : A → A → A), L1582 A op → L4492 A op) := fun A op h => c2_4492_prove A op (c1582_2_prove A op h)
#print axioms c1582_4492_prove
