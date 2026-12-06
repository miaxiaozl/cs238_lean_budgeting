import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L931 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) (op y y)))
def L994 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op x x)))
def L1385 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z z) x) z))
def L1424 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) u) u))
def L1815 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w y) u))
def L2011 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op x z))
def L3261 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y (op y x)))
def L3290 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z (op x z)))
def L3601 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y x) z))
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

theorem c1815_2_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op (op p p) p)) := h p p p p p
    have step1 : q = (op (op p p) (op (op p p) p)) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1815_2_prove

theorem c2_994_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L994 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_994_prove

theorem c1815_994_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L994 A op) := fun A op h => c2_994_prove A op (c1815_2_prove A op h)
#print axioms c1815_994_prove

theorem c2_3261_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3261 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3261_prove

theorem c1815_3261_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L3261 A op) := fun A op h => c2_3261_prove A op (c1815_2_prove A op h)
#print axioms c1815_3261_prove

theorem c2_2011_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2011 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2011_prove

theorem c1815_2011_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L2011 A op) := fun A op h => c2_2011_prove A op (c1815_2_prove A op h)
#print axioms c1815_2011_prove

theorem c2_1385_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1385 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1385_prove

theorem c1815_1385_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L1385 A op) := fun A op h => c2_1385_prove A op (c1815_2_prove A op h)
#print axioms c1815_1385_prove

theorem c2_3290_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3290 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3290_prove

theorem c1815_3290_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L3290 A op) := fun A op h => c2_3290_prove A op (c1815_2_prove A op h)
#print axioms c1815_3290_prove

theorem c2_931_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L931 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_931_prove

theorem c1815_931_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L931 A op) := fun A op h => c2_931_prove A op (c1815_2_prove A op h)
#print axioms c1815_931_prove

theorem c2_3601_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3601 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3601_prove

theorem c1815_3601_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L3601 A op) := fun A op h => c2_3601_prove A op (c1815_2_prove A op h)
#print axioms c1815_3601_prove

theorem c2_1424_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1424 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1424_prove

theorem c1815_1424_prove : (∀ (A : Type) (op : A → A → A), L1815 A op → L1424 A op) := fun A op h => c2_1424_prove A op (c1815_2_prove A op h)
#print axioms c1815_1424_prove
