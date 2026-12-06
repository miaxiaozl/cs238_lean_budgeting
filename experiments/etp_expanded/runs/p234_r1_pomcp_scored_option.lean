import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L293 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) x) w)
def L411 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op x (op x (op x x))))
def L787 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op z w) y)))
def L1033 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x (op y z)) z))
def L1416 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) w) y))
def L2539 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y x) z)) w)
def L3235 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) y) w)
def L3598 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op x w) u))
def L3946 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op z w)) x)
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

theorem c3235_411_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L411 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3235_411_prove

theorem c3235_20_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L20 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3235_20_prove

theorem c20_2539_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L2539 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_2539_prove

theorem c3235_2539_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L2539 A op) := fun A op h => c20_2539_prove A op (c3235_20_prove A op h)
#print axioms c3235_2539_prove

theorem c20_293_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L293 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_293_prove

theorem c3235_293_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L293 A op) := fun A op h => c20_293_prove A op (c3235_20_prove A op h)
#print axioms c3235_293_prove

theorem c20_3946_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3946 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3946_prove

theorem c3235_3946_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L3946 A op) := fun A op h => c20_3946_prove A op (c3235_20_prove A op h)
#print axioms c3235_3946_prove

theorem c20_3598_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3598 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3598_prove

theorem c3235_3598_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L3598 A op) := fun A op h => c20_3598_prove A op (c3235_20_prove A op h)
#print axioms c3235_3598_prove

theorem c20_1416_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1416 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1416_prove

theorem c3235_1416_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L1416 A op) := fun A op h => c20_1416_prove A op (c3235_20_prove A op h)
#print axioms c3235_1416_prove

theorem c20_787_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L787 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_787_prove

theorem c3235_787_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L787 A op) := fun A op h => c20_787_prove A op (c3235_20_prove A op h)
#print axioms c3235_787_prove

theorem c20_1033_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1033 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1033_prove

theorem c3235_1033_prove : (∀ (A : Type) (op : A → A → A), L3235 A op → L1033 A op) := fun A op h => c20_1033_prove A op (c3235_20_prove A op h)
#print axioms c3235_1033_prove
