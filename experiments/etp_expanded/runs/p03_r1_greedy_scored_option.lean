import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L418 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op y (op x z))))
def L1100 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op z z)) x))
def L1199 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w x)) z))
def L1277 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x x) x) z))
def L1337 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) y) y))
def L1455 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op y (op y y)))
def L2171 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) (op z z))
def L3364 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op x z)))
def L4098 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y y) z) z)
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

theorem c1337_6_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1337_6_prove

theorem c6_3364_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3364 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3364_prove

theorem c1337_3364_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L3364 A op) := fun A op h => c6_3364_prove A op (c1337_6_prove A op h)
#print axioms c1337_3364_prove

theorem c6_1455_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1455 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1455_prove

theorem c1337_1455_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L1455 A op) := fun A op h => c6_1455_prove A op (c1337_6_prove A op h)
#print axioms c1337_1455_prove

theorem c6_2171_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2171 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2171_prove

theorem c1337_2171_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L2171 A op) := fun A op h => c6_2171_prove A op (c1337_6_prove A op h)
#print axioms c1337_2171_prove

theorem c6_1277_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1277 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1277_prove

theorem c1337_1277_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L1277 A op) := fun A op h => c6_1277_prove A op (c1337_6_prove A op h)
#print axioms c1337_1277_prove

theorem c6_4098_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4098 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4098_prove

theorem c1337_4098_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L4098 A op) := fun A op h => c6_4098_prove A op (c1337_6_prove A op h)
#print axioms c1337_4098_prove

theorem c6_1100_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1100 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1100_prove

theorem c1337_1100_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L1100 A op) := fun A op h => c6_1100_prove A op (c1337_6_prove A op h)
#print axioms c1337_1100_prove

theorem c6_418_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L418 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_418_prove

theorem c1337_418_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L418 A op) := fun A op h => c6_418_prove A op (c1337_6_prove A op h)
#print axioms c1337_418_prove

theorem c6_1199_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1199 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1199_prove

theorem c1337_1199_prove : (∀ (A : Type) (op : A → A → A), L1337 A op → L1199 A op) := fun A op h => c6_1199_prove A op (c1337_6_prove A op h)
#print axioms c1337_1199_prove
