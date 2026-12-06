import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L646 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op y z) y)))
def L1433 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y (op x z)))
def L1920 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op x z)) (op w u))
def L2434 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op w w))) u)
def L2518 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) y)) y)
def L3462 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op y x) y))
def L4010 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y y)) y)
def L4324 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op y (op z y))
def L4429 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op (op z w) z)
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

theorem c2518_7_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op (op v0 v1) v0) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v0)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v0 (op (op v1 v0) v0))))
  have derived3 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (derived1 v1 (op (op v0 v0) v1)))
  exact (derived3 x (op y z))
#print axioms c2518_7_prove

theorem c7_4429_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4429 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4429_prove

theorem c2518_4429_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L4429 A op) := fun A op h => c7_4429_prove A op (c2518_7_prove A op h)
#print axioms c2518_4429_prove

theorem c7_3462_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3462 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3462_prove

theorem c2518_3462_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L3462 A op) := fun A op h => c7_3462_prove A op (c2518_7_prove A op h)
#print axioms c2518_3462_prove

theorem c7_1920_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1920 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1920_prove

theorem c2518_1920_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L1920 A op) := fun A op h => c7_1920_prove A op (c2518_7_prove A op h)
#print axioms c2518_1920_prove

theorem c7_1433_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1433 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1433_prove

theorem c2518_1433_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L1433 A op) := fun A op h => c7_1433_prove A op (c2518_7_prove A op h)
#print axioms c2518_1433_prove

theorem c7_646_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L646 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_646_prove

theorem c2518_646_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L646 A op) := fun A op h => c7_646_prove A op (c2518_7_prove A op h)
#print axioms c2518_646_prove

theorem c7_4010_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4010 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4010_prove

theorem c2518_4010_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L4010 A op) := fun A op h => c7_4010_prove A op (c2518_7_prove A op h)
#print axioms c2518_4010_prove

theorem c7_4324_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4324 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4324_prove

theorem c2518_4324_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L4324 A op) := fun A op h => c7_4324_prove A op (c2518_7_prove A op h)
#print axioms c2518_4324_prove

theorem c7_2434_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2434 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2434_prove

theorem c2518_2434_prove : (∀ (A : Type) (op : A → A → A), L2518 A op → L2434 A op) := fun A op h => c7_2434_prove A op (c2518_7_prove A op h)
#print axioms c2518_2434_prove
