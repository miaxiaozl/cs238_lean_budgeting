import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L529 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op z y))))
def L1001 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op y z)))
def L1608 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op y x)))
def L1706 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op z y) y))
def L1735 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op y z) y))
def L2056 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) x) (op z x))
def L2058 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) x) (op z z))
def L2891 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) z) y)
def L4234 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) z) y)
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

theorem c7_2056_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2056 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2056_prove

theorem c6_2058_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2058 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2058_prove

theorem c2_1001_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1001 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1001_prove

theorem c7_529_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L529 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_529_prove

theorem c7_1001_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1001 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1001_prove

theorem c6_2891_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2891 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2891_prove

theorem c7_1608_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1608 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1608_prove

theorem c2_2891_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2891 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2891_prove

theorem c2_1608_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1608 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1608_prove

theorem c7_1735_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1735 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1735_prove

theorem c2_4234_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4234 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4234_prove

theorem c2_2058_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2058 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2058_prove

theorem c6_1001_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1001 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1001_prove

theorem c2_1735_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1735 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1735_prove

theorem c6_1735_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1735 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1735_prove

theorem c2_2056_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2056 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2056_prove

theorem c6_4234_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4234 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4234_prove

theorem c7_2891_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2891 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2891_prove

theorem c7_4234_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4234 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4234_prove

theorem c6_1608_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1608 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1608_prove

theorem c7_2058_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2058 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2058_prove

theorem c2_529_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L529 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_529_prove

theorem c6_2056_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2056 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2056_prove

theorem c6_529_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L529 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_529_prove
