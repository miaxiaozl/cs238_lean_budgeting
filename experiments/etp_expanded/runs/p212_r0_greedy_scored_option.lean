import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L141 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z y) w))
def L470 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op x (op z y))))
def L591 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op x w))))
def L722 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op y z) w)))
def L2005 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z z)) (op w y))
def L2426 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w z))) y)
def L2781 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op x z)) w)
def L3247 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) u) x)
def L4300 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op z (op x y))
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

theorem c2426_2_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2426_2_prove

theorem c2_591_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L591 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_591_prove

theorem c2426_591_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L591 A op) := fun A op h => c2_591_prove A op (c2426_2_prove A op h)
#print axioms c2426_591_prove

theorem c2_2005_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2005 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2005_prove

theorem c2426_2005_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L2005 A op) := fun A op h => c2_2005_prove A op (c2426_2_prove A op h)
#print axioms c2426_2005_prove

theorem c2_3247_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3247 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3247_prove

theorem c2426_3247_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L3247 A op) := fun A op h => c2_3247_prove A op (c2426_2_prove A op h)
#print axioms c2426_3247_prove

theorem c2_722_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L722 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_722_prove

theorem c2426_722_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L722 A op) := fun A op h => c2_722_prove A op (c2426_2_prove A op h)
#print axioms c2426_722_prove

theorem c2_470_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L470 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_470_prove

theorem c2426_470_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L470 A op) := fun A op h => c2_470_prove A op (c2426_2_prove A op h)
#print axioms c2426_470_prove

theorem c2_141_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L141 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_141_prove

theorem c2426_141_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L141 A op) := fun A op h => c2_141_prove A op (c2426_2_prove A op h)
#print axioms c2426_141_prove

theorem c2_2781_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2781 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2781_prove

theorem c2426_2781_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L2781 A op) := fun A op h => c2_2781_prove A op (c2426_2_prove A op h)
#print axioms c2426_2781_prove

theorem c2_4300_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4300 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4300_prove

theorem c2426_4300_prove : (∀ (A : Type) (op : A → A → A), L2426 A op → L4300 A op) := fun A op h => c2_4300_prove A op (c2426_2_prove A op h)
#print axioms c2426_4300_prove
