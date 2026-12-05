import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L441 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op y (op y z))))
def L465 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op x (op x z))))
def L1314 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y x) x) z))
def L1370 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) y) x))
def L1855 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y x)) (op z z))
def L2342 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op y y))) z)
def L3100 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x y) z) w) w)
def L3929 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op y y)) z)
def L4067 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) x)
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

theorem c2342_6_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2342_6_prove

theorem c6_1314_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1314 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1314_prove

theorem c2342_1314_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L1314 A op) := fun A op h => c6_1314_prove A op (c2342_6_prove A op h)
#print axioms c2342_1314_prove

theorem c6_1370_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1370 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1370_prove

theorem c2342_1370_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L1370 A op) := fun A op h => c6_1370_prove A op (c2342_6_prove A op h)
#print axioms c2342_1370_prove

theorem c6_465_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L465 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_465_prove

theorem c2342_465_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L465 A op) := fun A op h => c6_465_prove A op (c2342_6_prove A op h)
#print axioms c2342_465_prove

theorem c6_1855_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1855 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1855_prove

theorem c2342_1855_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L1855 A op) := fun A op h => c6_1855_prove A op (c2342_6_prove A op h)
#print axioms c2342_1855_prove

theorem c6_3929_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3929 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3929_prove

theorem c2342_3929_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L3929 A op) := fun A op h => c6_3929_prove A op (c2342_6_prove A op h)
#print axioms c2342_3929_prove

theorem c6_441_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L441 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_441_prove

theorem c2342_441_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L441 A op) := fun A op h => c6_441_prove A op (c2342_6_prove A op h)
#print axioms c2342_441_prove

theorem c6_4067_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4067 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4067_prove

theorem c2342_4067_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L4067 A op) := fun A op h => c6_4067_prove A op (c2342_6_prove A op h)
#print axioms c2342_4067_prove

theorem c6_3100_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3100 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3100_prove

theorem c2342_3100_prove : (∀ (A : Type) (op : A → A → A), L2342 A op → L3100 A op) := fun A op h => c6_3100_prove A op (c2342_6_prove A op h)
#print axioms c2342_3100_prove
