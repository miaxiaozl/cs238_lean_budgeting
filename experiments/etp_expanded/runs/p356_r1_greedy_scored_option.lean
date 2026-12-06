import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L799 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w y) w)))
def L1006 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op z z)))
def L1467 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z (op y z)))
def L2213 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op x y))
def L2353 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z y))) z)
def L2637 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) w)) u)
def L3090 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) z) y) y)
def L3160 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) z) x) y)
def L4588 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) x) = (op (op y x) y)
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

theorem c2353_2_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2353_2_prove

theorem c2_2637_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2637 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2637_prove

theorem c2353_2637_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L2637 A op) := fun A op h => c2_2637_prove A op (c2353_2_prove A op h)
#print axioms c2353_2637_prove

theorem c2_3160_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3160 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3160_prove

theorem c2353_3160_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L3160 A op) := fun A op h => c2_3160_prove A op (c2353_2_prove A op h)
#print axioms c2353_3160_prove

theorem c2_4588_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4588 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4588_prove

theorem c2353_4588_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L4588 A op) := fun A op h => c2_4588_prove A op (c2353_2_prove A op h)
#print axioms c2353_4588_prove

theorem c2_1006_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1006 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1006_prove

theorem c2353_1006_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L1006 A op) := fun A op h => c2_1006_prove A op (c2353_2_prove A op h)
#print axioms c2353_1006_prove

theorem c2_2213_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2213 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2213_prove

theorem c2353_2213_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L2213 A op) := fun A op h => c2_2213_prove A op (c2353_2_prove A op h)
#print axioms c2353_2213_prove

theorem c2_3090_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3090 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3090_prove

theorem c2353_3090_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L3090 A op) := fun A op h => c2_3090_prove A op (c2353_2_prove A op h)
#print axioms c2353_3090_prove

theorem c2_799_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L799 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_799_prove

theorem c2353_799_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L799 A op) := fun A op h => c2_799_prove A op (c2353_2_prove A op h)
#print axioms c2353_799_prove

theorem c2_1467_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1467 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1467_prove

theorem c2353_1467_prove : (∀ (A : Type) (op : A → A → A), L2353 A op → L1467 A op) := fun A op h => c2_1467_prove A op (c2353_2_prove A op h)
#print axioms c2353_1467_prove
