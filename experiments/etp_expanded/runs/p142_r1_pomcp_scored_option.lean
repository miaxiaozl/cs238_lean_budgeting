import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L683 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op y z) y)))
def L1147 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x x)) y))
def L1850 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) (op y x))
def L1956 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y z)) (op w w))
def L2131 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) x) (op z y))
def L2413 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op z w))) w)
def L3313 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x (op z z)))
def L3910 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op z w)) y)
def L4028 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op z y)) z)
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

theorem c2413_2_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2413_2_prove

theorem c2_683_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L683 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_683_prove

theorem c2413_683_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L683 A op) := fun A op h => c2_683_prove A op (c2413_2_prove A op h)
#print axioms c2413_683_prove

theorem c2_3313_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3313 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3313_prove

theorem c2413_3313_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L3313 A op) := fun A op h => c2_3313_prove A op (c2413_2_prove A op h)
#print axioms c2413_3313_prove

theorem c2_1147_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1147 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1147_prove

theorem c2413_1147_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L1147 A op) := fun A op h => c2_1147_prove A op (c2413_2_prove A op h)
#print axioms c2413_1147_prove

theorem c2_2131_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2131 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2131_prove

theorem c2413_2131_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L2131 A op) := fun A op h => c2_2131_prove A op (c2413_2_prove A op h)
#print axioms c2413_2131_prove

theorem c2_4028_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4028 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4028_prove

theorem c2413_4028_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L4028 A op) := fun A op h => c2_4028_prove A op (c2413_2_prove A op h)
#print axioms c2413_4028_prove

theorem c2_1850_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1850 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1850_prove

theorem c2413_1850_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L1850 A op) := fun A op h => c2_1850_prove A op (c2413_2_prove A op h)
#print axioms c2413_1850_prove

theorem c2_3910_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3910 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3910_prove

theorem c2413_3910_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L3910 A op) := fun A op h => c2_3910_prove A op (c2413_2_prove A op h)
#print axioms c2413_3910_prove

theorem c2_1956_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1956 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1956_prove

theorem c2413_1956_prove : (∀ (A : Type) (op : A → A → A), L2413 A op → L1956 A op) := fun A op h => c2_1956_prove A op (c2413_2_prove A op h)
#print axioms c2413_1956_prove
