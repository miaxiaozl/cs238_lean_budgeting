import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L588 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op x x))))
def L1589 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op z (op x w)))
def L2087 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) x) (op x x))
def L2139 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) y) (op y z))
def L2334 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op x z))) y)
def L4152 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op x z) w) w)
def L4321 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op y (op x y))
def L4391 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op (op y z) x)
def L4573 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w w) y)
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

theorem c2139_2_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) (op p p)) := h p p p
    have step1 : q = (op (op (op p p) p) (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2139_2_prove

theorem c2_4152_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4152 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4152_prove

theorem c2139_4152_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L4152 A op) := fun A op h => c2_4152_prove A op (c2139_2_prove A op h)
#print axioms c2139_4152_prove

theorem c2_588_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L588 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_588_prove

theorem c2139_588_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L588 A op) := fun A op h => c2_588_prove A op (c2139_2_prove A op h)
#print axioms c2139_588_prove

theorem c2_2087_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2087 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2087_prove

theorem c2139_2087_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L2087 A op) := fun A op h => c2_2087_prove A op (c2139_2_prove A op h)
#print axioms c2139_2087_prove

theorem c2_4321_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4321 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4321_prove

theorem c2139_4321_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L4321 A op) := fun A op h => c2_4321_prove A op (c2139_2_prove A op h)
#print axioms c2139_4321_prove

theorem c2_4573_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4573 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4573_prove

theorem c2139_4573_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L4573 A op) := fun A op h => c2_4573_prove A op (c2139_2_prove A op h)
#print axioms c2139_4573_prove

theorem c2_2334_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2334 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2334_prove

theorem c2139_2334_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L2334 A op) := fun A op h => c2_2334_prove A op (c2139_2_prove A op h)
#print axioms c2139_2334_prove

theorem c2_1589_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1589 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1589_prove

theorem c2139_1589_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L1589 A op) := fun A op h => c2_1589_prove A op (c2139_2_prove A op h)
#print axioms c2139_1589_prove

theorem c2_4391_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4391 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4391_prove

theorem c2139_4391_prove : (∀ (A : Type) (op : A → A → A), L2139 A op → L4391 A op) := fun A op h => c2_4391_prove A op (c2139_2_prove A op h)
#print axioms c2139_4391_prove
