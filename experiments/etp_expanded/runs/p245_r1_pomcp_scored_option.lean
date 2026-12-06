import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L144 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) z))
def L1145 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op y (op z w)) u))
def L1490 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op y (op x z)))
def L1718 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op (op x x) x))
def L2507 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x y) y)) y)
def L3809 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z y) (op y w))
def L3891 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y (op y y)) y)
def L4062 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w u)) w)
def L4481 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op y x) z)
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

theorem c1145_7_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p (op p p)) p)) := h p p p p p
    have step1 : q = (op p (op (op p (op p p)) p)) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1145_7_prove

theorem c7_3891_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3891 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3891_prove

theorem c1145_3891_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L3891 A op) := fun A op h => c7_3891_prove A op (c1145_7_prove A op h)
#print axioms c1145_3891_prove

theorem c7_1718_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1718 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1718_prove

theorem c1145_1718_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L1718 A op) := fun A op h => c7_1718_prove A op (c1145_7_prove A op h)
#print axioms c1145_1718_prove

theorem c7_3809_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3809 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3809_prove

theorem c1145_3809_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L3809 A op) := fun A op h => c7_3809_prove A op (c1145_7_prove A op h)
#print axioms c1145_3809_prove

theorem c7_1490_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1490 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1490_prove

theorem c1145_1490_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L1490 A op) := fun A op h => c7_1490_prove A op (c1145_7_prove A op h)
#print axioms c1145_1490_prove

theorem c7_2507_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2507 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2507_prove

theorem c1145_2507_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L2507 A op) := fun A op h => c7_2507_prove A op (c1145_7_prove A op h)
#print axioms c1145_2507_prove

theorem c7_144_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L144 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_144_prove

theorem c1145_144_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L144 A op) := fun A op h => c7_144_prove A op (c1145_7_prove A op h)
#print axioms c1145_144_prove

theorem c7_4062_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4062 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4062_prove

theorem c1145_4062_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L4062 A op) := fun A op h => c7_4062_prove A op (c1145_7_prove A op h)
#print axioms c1145_4062_prove

theorem c7_4481_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4481 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4481_prove

theorem c1145_4481_prove : (∀ (A : Type) (op : A → A → A), L1145 A op → L4481 A op) := fun A op h => c7_4481_prove A op (c1145_7_prove A op h)
#print axioms c1145_4481_prove
