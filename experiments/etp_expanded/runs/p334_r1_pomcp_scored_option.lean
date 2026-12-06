import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L112 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) z))
def L413 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op x (op y x))))
def L795 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w x) u)))
def L1532 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op y (op z y)))
def L1616 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op z w)))
def L2872 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op y y)) x) x)
def L4181 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op y z) y) w)
def L4240 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z z) w) w)
def L4657 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) y) = (op (op x z) w)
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

theorem c1532_20_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L20 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p (op p p))) := h p p p
    have step1 : q = (op (op p p) (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1532_20_prove

theorem c20_4181_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4181 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4181_prove

theorem c1532_4181_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L4181 A op) := fun A op h => c20_4181_prove A op (c1532_20_prove A op h)
#print axioms c1532_4181_prove

theorem c20_4657_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4657 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4657_prove

theorem c1532_4657_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L4657 A op) := fun A op h => c20_4657_prove A op (c1532_20_prove A op h)
#print axioms c1532_4657_prove

theorem c20_413_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L413 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_413_prove

theorem c1532_413_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L413 A op) := fun A op h => c20_413_prove A op (c1532_20_prove A op h)
#print axioms c1532_413_prove

theorem c20_1616_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1616 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1616_prove

theorem c1532_1616_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L1616 A op) := fun A op h => c20_1616_prove A op (c1532_20_prove A op h)
#print axioms c1532_1616_prove

theorem c20_112_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L112 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_112_prove

theorem c1532_112_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L112 A op) := fun A op h => c20_112_prove A op (c1532_20_prove A op h)
#print axioms c1532_112_prove

theorem c20_795_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L795 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_795_prove

theorem c1532_795_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L795 A op) := fun A op h => c20_795_prove A op (c1532_20_prove A op h)
#print axioms c1532_795_prove

theorem c20_4240_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4240 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4240_prove

theorem c1532_4240_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L4240 A op) := fun A op h => c20_4240_prove A op (c1532_20_prove A op h)
#print axioms c1532_4240_prove

theorem c20_2872_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L2872 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_2872_prove

theorem c1532_2872_prove : (∀ (A : Type) (op : A → A → A), L1532 A op → L2872 A op) := fun A op h => c20_2872_prove A op (c1532_20_prove A op h)
#print axioms c1532_2872_prove
