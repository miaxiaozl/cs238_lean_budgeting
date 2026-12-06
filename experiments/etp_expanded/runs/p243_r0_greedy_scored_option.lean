import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L1926 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y x)) (op y z))
def L2016 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op y z))
def L2362 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op z w))) w)
def L2408 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op z z))) z)
def L3073 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) x) z) z)
def L3346 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op x (op y y)))
def L3766 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) (op z z))
def L3829 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) (op z z))
def L4613 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) y) = (op (op y z) w)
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

theorem c2016_2_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p p)) (op p p)) := h p p p p
    have step1 : q = (op (op p (op p p)) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2016_2_prove

theorem c2_4613_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4613 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4613_prove

theorem c2016_4613_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L4613 A op) := fun A op h => c2_4613_prove A op (c2016_2_prove A op h)
#print axioms c2016_4613_prove

theorem c2_3346_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3346 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3346_prove

theorem c2016_3346_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L3346 A op) := fun A op h => c2_3346_prove A op (c2016_2_prove A op h)
#print axioms c2016_3346_prove

theorem c2_2408_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2408 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2408_prove

theorem c2016_2408_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L2408 A op) := fun A op h => c2_2408_prove A op (c2016_2_prove A op h)
#print axioms c2016_2408_prove

theorem c2_1926_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1926 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1926_prove

theorem c2016_1926_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L1926 A op) := fun A op h => c2_1926_prove A op (c2016_2_prove A op h)
#print axioms c2016_1926_prove

theorem c2_3829_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3829 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3829_prove

theorem c2016_3829_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L3829 A op) := fun A op h => c2_3829_prove A op (c2016_2_prove A op h)
#print axioms c2016_3829_prove

theorem c2_2362_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2362 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2362_prove

theorem c2016_2362_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L2362 A op) := fun A op h => c2_2362_prove A op (c2016_2_prove A op h)
#print axioms c2016_2362_prove

theorem c2_3073_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3073 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3073_prove

theorem c2016_3073_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L3073 A op) := fun A op h => c2_3073_prove A op (c2016_2_prove A op h)
#print axioms c2016_3073_prove

theorem c2_3766_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3766 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3766_prove

theorem c2016_3766_prove : (∀ (A : Type) (op : A → A → A), L2016 A op → L3766 A op) := fun A op h => c2_3766_prove A op (c2016_2_prove A op h)
#print axioms c2016_3766_prove
