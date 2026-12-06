import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L711 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op x z) z)))
def L861 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op z y)))
def L1360 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z x) z) w))
def L1390 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z z) y) w))
def L2218 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op y y))
def L2232 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op u x))
def L2748 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op y y)) z)
def L3289 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z (op x y)))
def L3717 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x x) (op z x))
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

theorem c1360_6_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op v0 v2) v0) v0)))) (Eq.symm (h (op (op (op v0 v1) v0) v0) v2 v0 v0)))
  exact (Eq.symm (derived1 y y x))
#print axioms c1360_6_prove

theorem c6_2218_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2218 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2218_prove

theorem c1360_2218_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L2218 A op) := fun A op h => c6_2218_prove A op (c1360_6_prove A op h)
#print axioms c1360_2218_prove

theorem c1360_37_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L37 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op v0 v2) v0) v0)))) (Eq.symm (h (op (op (op v0 v1) v0) v0) v2 v0 v0)))
  exact (Eq.symm (derived1 (op y z) w x))
#print axioms c1360_37_prove

theorem c6_861_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L861 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_861_prove

theorem c1360_861_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L861 A op) := fun A op h => c6_861_prove A op (c1360_6_prove A op h)
#print axioms c1360_861_prove

theorem c6_711_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L711 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_711_prove

theorem c1360_711_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L711 A op) := fun A op h => c6_711_prove A op (c1360_6_prove A op h)
#print axioms c1360_711_prove

theorem c6_2748_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2748 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2748_prove

theorem c1360_2748_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L2748 A op) := fun A op h => c6_2748_prove A op (c1360_6_prove A op h)
#print axioms c1360_2748_prove

theorem c6_2232_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2232 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2232_prove

theorem c1360_2232_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L2232 A op) := fun A op h => c6_2232_prove A op (c1360_6_prove A op h)
#print axioms c1360_2232_prove

theorem c6_1390_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1390 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1390_prove

theorem c1360_1390_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L1390 A op) := fun A op h => c6_1390_prove A op (c1360_6_prove A op h)
#print axioms c1360_1390_prove

theorem c6_3289_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3289 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3289_prove

theorem c1360_3289_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L3289 A op) := fun A op h => c6_3289_prove A op (c1360_6_prove A op h)
#print axioms c1360_3289_prove

theorem c6_3717_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3717 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3717_prove

theorem c1360_3717_prove : (∀ (A : Type) (op : A → A → A), L1360 A op → L3717 A op) := fun A op h => c6_3717_prove A op (c1360_6_prove A op h)
#print axioms c1360_3717_prove
