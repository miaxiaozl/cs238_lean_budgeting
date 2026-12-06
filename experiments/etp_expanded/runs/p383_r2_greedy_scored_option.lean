import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L196 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z z))
def L486 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z (op x w))))
def L1523 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op x (op z z)))
def L2003 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z z)) (op z w))
def L2432 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w w))) z)
def L2569 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) x)) z)
def L4106 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y z) y) z)
def L4182 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) z) x)
def L4493 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op z y) x)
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

theorem c2432_2_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2432_2_prove

theorem c2_2569_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2569 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2569_prove

theorem c2432_2569_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L2569 A op) := fun A op h => c2_2569_prove A op (c2432_2_prove A op h)
#print axioms c2432_2569_prove

theorem c2_486_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L486 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_486_prove

theorem c2432_486_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L486 A op) := fun A op h => c2_486_prove A op (c2432_2_prove A op h)
#print axioms c2432_486_prove

theorem c2_4182_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4182 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4182_prove

theorem c2432_4182_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L4182 A op) := fun A op h => c2_4182_prove A op (c2432_2_prove A op h)
#print axioms c2432_4182_prove

theorem c2_4493_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4493 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4493_prove

theorem c2432_4493_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L4493 A op) := fun A op h => c2_4493_prove A op (c2432_2_prove A op h)
#print axioms c2432_4493_prove

theorem c2_2003_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2003 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2003_prove

theorem c2432_2003_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L2003 A op) := fun A op h => c2_2003_prove A op (c2432_2_prove A op h)
#print axioms c2432_2003_prove

theorem c2_4106_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4106 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4106_prove

theorem c2432_4106_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L4106 A op) := fun A op h => c2_4106_prove A op (c2432_2_prove A op h)
#print axioms c2432_4106_prove

theorem c2_1523_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1523 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1523_prove

theorem c2432_1523_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L1523 A op) := fun A op h => c2_1523_prove A op (c2432_2_prove A op h)
#print axioms c2432_1523_prove

theorem c2_196_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L196 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_196_prove

theorem c2432_196_prove : (∀ (A : Type) (op : A → A → A), L2432 A op → L196 A op) := fun A op h => c2_196_prove A op (c2432_2_prove A op h)
#print axioms c2432_196_prove
