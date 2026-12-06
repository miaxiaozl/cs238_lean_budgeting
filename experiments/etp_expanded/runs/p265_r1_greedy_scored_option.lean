import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L114 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x x) x))
def L533 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op z (op w y))))
def L1836 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x x)) (op y z))
def L2428 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w z))) w)
def L2972 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op y z)) w) u)
def L3135 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) z) w) y)
def L3197 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) y) y) x)
def L3450 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op u x)))
def L3726 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x y) (op y z))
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

theorem c2972_2_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p (op p p)) p) p) := h p p p p p
    have step1 : q = (op (op (op p (op p p)) p) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2972_2_prove

theorem c2_2428_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2428 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2428_prove

theorem c2972_2428_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L2428 A op) := fun A op h => c2_2428_prove A op (c2972_2_prove A op h)
#print axioms c2972_2428_prove

theorem c2_3450_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3450 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3450_prove

theorem c2972_3450_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L3450 A op) := fun A op h => c2_3450_prove A op (c2972_2_prove A op h)
#print axioms c2972_3450_prove

theorem c2_3197_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3197 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3197_prove

theorem c2972_3197_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L3197 A op) := fun A op h => c2_3197_prove A op (c2972_2_prove A op h)
#print axioms c2972_3197_prove

theorem c2_3135_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3135 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3135_prove

theorem c2972_3135_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L3135 A op) := fun A op h => c2_3135_prove A op (c2972_2_prove A op h)
#print axioms c2972_3135_prove

theorem c2_533_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L533 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_533_prove

theorem c2972_533_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L533 A op) := fun A op h => c2_533_prove A op (c2972_2_prove A op h)
#print axioms c2972_533_prove

theorem c2_1836_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1836 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1836_prove

theorem c2972_1836_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L1836 A op) := fun A op h => c2_1836_prove A op (c2972_2_prove A op h)
#print axioms c2972_1836_prove

theorem c2_114_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L114 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_114_prove

theorem c2972_114_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L114 A op) := fun A op h => c2_114_prove A op (c2972_2_prove A op h)
#print axioms c2972_114_prove

theorem c2_3726_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3726 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3726_prove

theorem c2972_3726_prove : (∀ (A : Type) (op : A → A → A), L2972 A op → L3726 A op) := fun A op h => c2_3726_prove A op (c2972_2_prove A op h)
#print axioms c2972_3726_prove
