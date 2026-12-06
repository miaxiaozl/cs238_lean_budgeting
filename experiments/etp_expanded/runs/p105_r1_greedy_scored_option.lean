import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L98 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w u)))
def L528 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op z x))))
def L553 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op x (op w u))))
def L1016 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) (op u z)))
def L1165 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y x)) z))
def L2600 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z y) w)) u)
def L2933 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op x z)) w) z)
def L3343 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op x (op x y)))
def L4170 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y y) z) x)
def L4687 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op z w) y)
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

theorem c2600_2_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2600_2_prove

theorem c2_4170_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4170 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4170_prove

theorem c2600_4170_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L4170 A op) := fun A op h => c2_4170_prove A op (c2600_2_prove A op h)
#print axioms c2600_4170_prove

theorem c2_2933_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2933 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2933_prove

theorem c2600_2933_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L2933 A op) := fun A op h => c2_2933_prove A op (c2600_2_prove A op h)
#print axioms c2600_2933_prove

theorem c2_528_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L528 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_528_prove

theorem c2600_528_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L528 A op) := fun A op h => c2_528_prove A op (c2600_2_prove A op h)
#print axioms c2600_528_prove

theorem c2_1165_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1165 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1165_prove

theorem c2600_1165_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L1165 A op) := fun A op h => c2_1165_prove A op (c2600_2_prove A op h)
#print axioms c2600_1165_prove

theorem c2_553_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L553 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_553_prove

theorem c2600_553_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L553 A op) := fun A op h => c2_553_prove A op (c2600_2_prove A op h)
#print axioms c2600_553_prove

theorem c2_4687_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4687 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4687_prove

theorem c2600_4687_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L4687 A op) := fun A op h => c2_4687_prove A op (c2600_2_prove A op h)
#print axioms c2600_4687_prove

theorem c2_1016_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1016 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1016_prove

theorem c2600_1016_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L1016 A op) := fun A op h => c2_1016_prove A op (c2600_2_prove A op h)
#print axioms c2600_1016_prove

theorem c2_3343_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3343 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3343_prove

theorem c2600_3343_prove : (∀ (A : Type) (op : A → A → A), L2600 A op → L3343 A op) := fun A op h => c2_3343_prove A op (c2600_2_prove A op h)
#print axioms c2600_3343_prove
