import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L474 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op y (op x y))))
def L959 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z x) (op w u)))
def L1005 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op z y)))
def L1208 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w z)) y))
def L1688 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op x z) y))
def L2301 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x (op y x))) y)
def L3285 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op y (op z y)))
def L4069 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op x x) y) z)
def L4084 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op y x) y) y)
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

theorem c2_959_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L959 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_959_prove

theorem c2_4069_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4069 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4069_prove

theorem c2_474_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L474 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_474_prove

theorem c20_3285_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3285 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3285_prove

theorem c6_959_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L959 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_959_prove

theorem c20_1688_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1688 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1688_prove

theorem c20_4084_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4084 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4084_prove

theorem c6_4069_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4069 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4069_prove

theorem c2_4084_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4084 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4084_prove

theorem c6_4084_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4084 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4084_prove

theorem c20_1208_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1208 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1208_prove

theorem c20_4069_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4069 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4069_prove

theorem c6_1688_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1688 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1688_prove

theorem c6_1005_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1005 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1005_prove

theorem c6_474_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L474 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_474_prove

theorem c6_3285_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3285 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3285_prove

theorem c6_1208_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1208 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1208_prove

theorem c2_3285_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3285 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3285_prove

theorem c20_959_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L959 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_959_prove

theorem c2_1208_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1208 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1208_prove

theorem c20_1005_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1005 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1005_prove

theorem c2_1005_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1005 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1005_prove

theorem c2_1688_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1688 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1688_prove

theorem c20_474_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L474 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_474_prove
