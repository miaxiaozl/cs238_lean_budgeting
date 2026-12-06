import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L1356 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z x) y) w))
def L1417 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) w) z))
def L1989 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) (op w z))
def L2438 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op w u))) w)
def L2503 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x y) x)) x)
def L2763 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op z z)) z)
def L2996 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z y)) y) z)
def L3418 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op y y)))
def L3716 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x x) (op y z))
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

theorem c1417_2_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1417_2_prove

theorem c2_2438_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2438 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2438_prove

theorem c1417_2438_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L2438 A op) := fun A op h => c2_2438_prove A op (c1417_2_prove A op h)
#print axioms c1417_2438_prove

theorem c2_1989_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1989 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1989_prove

theorem c1417_1989_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L1989 A op) := fun A op h => c2_1989_prove A op (c1417_2_prove A op h)
#print axioms c1417_1989_prove

theorem c2_2503_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2503 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2503_prove

theorem c1417_2503_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L2503 A op) := fun A op h => c2_2503_prove A op (c1417_2_prove A op h)
#print axioms c1417_2503_prove

theorem c2_3418_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3418 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3418_prove

theorem c1417_3418_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L3418 A op) := fun A op h => c2_3418_prove A op (c1417_2_prove A op h)
#print axioms c1417_3418_prove

theorem c2_3716_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3716 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3716_prove

theorem c1417_3716_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L3716 A op) := fun A op h => c2_3716_prove A op (c1417_2_prove A op h)
#print axioms c1417_3716_prove

theorem c2_2996_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2996 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2996_prove

theorem c1417_2996_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L2996 A op) := fun A op h => c2_2996_prove A op (c1417_2_prove A op h)
#print axioms c1417_2996_prove

theorem c2_1356_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1356 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1356_prove

theorem c1417_1356_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L1356 A op) := fun A op h => c2_1356_prove A op (c1417_2_prove A op h)
#print axioms c1417_1356_prove

theorem c2_2763_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2763 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2763_prove

theorem c1417_2763_prove : (∀ (A : Type) (op : A → A → A), L1417 A op → L2763 A op) := fun A op h => c2_2763_prove A op (c1417_2_prove A op h)
#print axioms c1417_2763_prove
