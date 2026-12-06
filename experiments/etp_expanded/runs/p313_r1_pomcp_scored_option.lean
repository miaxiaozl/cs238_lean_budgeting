import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L564 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op z z))))
def L573 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op x z))))
def L1185 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op z y)) y))
def L1473 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op z (op w x)))
def L2966 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) z) z)
def L3567 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z x) z))
def L3608 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y z) y))
def L4151 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op x z) w) z)
def L4537 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op y w) z)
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

theorem c2966_2_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p (op p p)) p) p) := h p p p
    have step1 : q = (op (op (op p (op p p)) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2966_2_prove

theorem c2_3567_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3567 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3567_prove

theorem c2966_3567_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L3567 A op) := fun A op h => c2_3567_prove A op (c2966_2_prove A op h)
#print axioms c2966_3567_prove

theorem c2_4151_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4151 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4151_prove

theorem c2966_4151_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L4151 A op) := fun A op h => c2_4151_prove A op (c2966_2_prove A op h)
#print axioms c2966_4151_prove

theorem c2_573_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L573 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_573_prove

theorem c2966_573_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L573 A op) := fun A op h => c2_573_prove A op (c2966_2_prove A op h)
#print axioms c2966_573_prove

theorem c2_4537_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4537 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4537_prove

theorem c2966_4537_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L4537 A op) := fun A op h => c2_4537_prove A op (c2966_2_prove A op h)
#print axioms c2966_4537_prove

theorem c2_1473_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1473 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1473_prove

theorem c2966_1473_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L1473 A op) := fun A op h => c2_1473_prove A op (c2966_2_prove A op h)
#print axioms c2966_1473_prove

theorem c2_564_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L564 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_564_prove

theorem c2966_564_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L564 A op) := fun A op h => c2_564_prove A op (c2966_2_prove A op h)
#print axioms c2966_564_prove

theorem c2_3608_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3608 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3608_prove

theorem c2966_3608_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L3608 A op) := fun A op h => c2_3608_prove A op (c2966_2_prove A op h)
#print axioms c2966_3608_prove

theorem c2_1185_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1185 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1185_prove

theorem c2966_1185_prove : (∀ (A : Type) (op : A → A → A), L2966 A op → L1185 A op) := fun A op h => c2_1185_prove A op (c2966_2_prove A op h)
#print axioms c2966_1185_prove
