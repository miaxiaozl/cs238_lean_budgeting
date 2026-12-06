import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L113 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y z) w))
def L842 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y y) (op x x)))
def L1492 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op y (op y y)))
def L1981 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op y z))
def L2357 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z z))) z)
def L2528 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x z) w)) w)
def L2733 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op x x)) x)
def L3131 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) z) y)
def L3447 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op w z)))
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

theorem c2357_2_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2357_2_prove

theorem c2_3447_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3447 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3447_prove

theorem c2357_3447_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L3447 A op) := fun A op h => c2_3447_prove A op (c2357_2_prove A op h)
#print axioms c2357_3447_prove

theorem c2_1492_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1492 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1492_prove

theorem c2357_1492_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L1492 A op) := fun A op h => c2_1492_prove A op (c2357_2_prove A op h)
#print axioms c2357_1492_prove

theorem c2_1981_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1981 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1981_prove

theorem c2357_1981_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L1981 A op) := fun A op h => c2_1981_prove A op (c2357_2_prove A op h)
#print axioms c2357_1981_prove

theorem c2_3131_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3131 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3131_prove

theorem c2357_3131_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L3131 A op) := fun A op h => c2_3131_prove A op (c2357_2_prove A op h)
#print axioms c2357_3131_prove

theorem c2_113_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L113 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_113_prove

theorem c2357_113_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L113 A op) := fun A op h => c2_113_prove A op (c2357_2_prove A op h)
#print axioms c2357_113_prove

theorem c2_2528_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2528 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2528_prove

theorem c2357_2528_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L2528 A op) := fun A op h => c2_2528_prove A op (c2357_2_prove A op h)
#print axioms c2357_2528_prove

theorem c2_842_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L842 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_842_prove

theorem c2357_842_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L842 A op) := fun A op h => c2_842_prove A op (c2357_2_prove A op h)
#print axioms c2357_842_prove

theorem c2_2733_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2733 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2733_prove

theorem c2357_2733_prove : (∀ (A : Type) (op : A → A → A), L2357 A op → L2733 A op) := fun A op h => c2_2733_prove A op (c2357_2_prove A op h)
#print axioms c2357_2733_prove
