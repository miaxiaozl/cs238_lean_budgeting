import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L584 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op z (op w y))))
def L1329 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y y) z) y))
def L1538 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op z (op x w)))
def L1628 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op y z) (op w (op u v)))
def L2590 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) y)) z)
def L2726 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op z z)) z)
def L2854 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op x y)) x) z)
def L3470 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op x (op (op y z) w))
def L4187 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op y z) w) y)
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

theorem c1329_6_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1329_6_prove

theorem c6_2854_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2854 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2854_prove

theorem c1329_2854_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L2854 A op) := fun A op h => c6_2854_prove A op (c1329_6_prove A op h)
#print axioms c1329_2854_prove

theorem c6_1628_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1628 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1628_prove

theorem c1329_1628_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L1628 A op) := fun A op h => c6_1628_prove A op (c1329_6_prove A op h)
#print axioms c1329_1628_prove

theorem c6_4187_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4187 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4187_prove

theorem c1329_4187_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L4187 A op) := fun A op h => c6_4187_prove A op (c1329_6_prove A op h)
#print axioms c1329_4187_prove

theorem c6_3470_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3470 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3470_prove

theorem c1329_3470_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L3470 A op) := fun A op h => c6_3470_prove A op (c1329_6_prove A op h)
#print axioms c1329_3470_prove

theorem c6_2726_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2726 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2726_prove

theorem c1329_2726_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L2726 A op) := fun A op h => c6_2726_prove A op (c1329_6_prove A op h)
#print axioms c1329_2726_prove

theorem c6_584_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L584 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_584_prove

theorem c1329_584_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L584 A op) := fun A op h => c6_584_prove A op (c1329_6_prove A op h)
#print axioms c1329_584_prove

theorem c6_1538_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1538 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1538_prove

theorem c1329_1538_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L1538 A op) := fun A op h => c6_1538_prove A op (c1329_6_prove A op h)
#print axioms c1329_1538_prove

theorem c6_2590_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2590 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2590_prove

theorem c1329_2590_prove : (∀ (A : Type) (op : A → A → A), L1329 A op → L2590 A op) := fun A op h => c6_2590_prove A op (c1329_6_prove A op h)
#print axioms c1329_2590_prove
