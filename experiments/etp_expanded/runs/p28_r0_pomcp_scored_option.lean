import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L604 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op w y))))
def L826 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x y) (op y y)))
def L1080 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op x z)) z))
def L1376 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) z) z))
def L1776 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y y) x))
def L1930 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y x)) (op z w))
def L4112 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op y z) w) x)
def L4132 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x y) y) z)
def L4464 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op (op z w) x)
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

theorem c1930_7_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v3 v0 v0 (op v0 (op v0 v0)))))) (Eq.symm (h v2 v3 (op v0 (op v0 v0)) v1)))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 (op v0 (op v0 v0)) v0 v0 v1))
  exact (derived4 x (op y z))
#print axioms c1930_7_prove

theorem c7_1776_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1776 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1776_prove

theorem c1930_1776_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L1776 A op) := fun A op h => c7_1776_prove A op (c1930_7_prove A op h)
#print axioms c1930_1776_prove

theorem c7_1080_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1080 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1080_prove

theorem c1930_1080_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L1080 A op) := fun A op h => c7_1080_prove A op (c1930_7_prove A op h)
#print axioms c1930_1080_prove

theorem c7_1376_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1376 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1376_prove

theorem c1930_1376_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L1376 A op) := fun A op h => c7_1376_prove A op (c1930_7_prove A op h)
#print axioms c1930_1376_prove

theorem c7_826_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L826 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_826_prove

theorem c1930_826_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L826 A op) := fun A op h => c7_826_prove A op (c1930_7_prove A op h)
#print axioms c1930_826_prove

theorem c7_604_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L604 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_604_prove

theorem c1930_604_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L604 A op) := fun A op h => c7_604_prove A op (c1930_7_prove A op h)
#print axioms c1930_604_prove

theorem c7_4132_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4132 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4132_prove

theorem c1930_4132_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L4132 A op) := fun A op h => c7_4132_prove A op (c1930_7_prove A op h)
#print axioms c1930_4132_prove

theorem c7_4464_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4464 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4464_prove

theorem c1930_4464_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L4464 A op) := fun A op h => c7_4464_prove A op (c1930_7_prove A op h)
#print axioms c1930_4464_prove

theorem c1930_4112_prove : (∀ (A : Type) (op : A → A → A), L1930 A op → L4112 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v3 v0 v0 (op v0 (op v0 v0)))))) (Eq.symm (h v2 v3 (op v0 (op v0 v0)) v1)))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 (op v0 (op v0 v0)) v0 v0 v1))
  exact (derived4 (op x x) (op (op (op y z) w) x))
#print axioms c1930_4112_prove
