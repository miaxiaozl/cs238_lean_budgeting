import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L59 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z y)))
def L227 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x z)) w)
def L337 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y z))
def L1038 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op x y)) x))
def L1122 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op y y)) x))
def L1516 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op x (op x y)))
def L2681 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z x)) z)
def L3292 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z (op y x)))
def L3360 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y (op z z)))
def L3808 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op y z))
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

theorem c227_6_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v2 v0) v0 v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 y y x))
#print axioms c227_6_prove

theorem c6_3360_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3360 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3360_prove

theorem c227_3360_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L3360 A op) := fun A op h => c6_3360_prove A op (c227_6_prove A op h)
#print axioms c227_3360_prove

theorem c6_2681_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2681 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2681_prove

theorem c227_2681_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L2681 A op) := fun A op h => c6_2681_prove A op (c227_6_prove A op h)
#print axioms c227_2681_prove

theorem c6_1038_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1038 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1038_prove

theorem c227_1038_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L1038 A op) := fun A op h => c6_1038_prove A op (c227_6_prove A op h)
#print axioms c227_1038_prove

theorem c6_3292_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3292 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3292_prove

theorem c227_3292_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L3292 A op) := fun A op h => c6_3292_prove A op (c227_6_prove A op h)
#print axioms c227_3292_prove

theorem c6_1516_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1516 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1516_prove

theorem c227_1516_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L1516 A op) := fun A op h => c6_1516_prove A op (c227_6_prove A op h)
#print axioms c227_1516_prove

theorem c6_59_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L59 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_59_prove

theorem c227_59_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L59 A op) := fun A op h => c6_59_prove A op (c227_6_prove A op h)
#print axioms c227_59_prove

theorem c6_1122_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1122 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1122_prove

theorem c227_1122_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L1122 A op) := fun A op h => c6_1122_prove A op (c227_6_prove A op h)
#print axioms c227_1122_prove

theorem c6_3808_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3808 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3808_prove

theorem c227_3808_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L3808 A op) := fun A op h => c6_3808_prove A op (c227_6_prove A op h)
#print axioms c227_3808_prove
