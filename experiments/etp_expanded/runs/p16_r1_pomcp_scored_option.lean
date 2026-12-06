import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L255 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op (op x x) x) x)
def L652 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op z x) w)))
def L929 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y z) (op x w)))
def L1095 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op z x)) w))
def L1570 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op x y)))
def L2034 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op y (op z w)) (op u v))
def L3048 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z w)) u) u)
def L3273 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x (op y z)))
def L4143 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) y) z)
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

theorem c1095_6_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op v2 (op v0 v2)) v0)))) (Eq.symm (h (op (op v1 (op v0 v1)) v0) v2 v0 v0)))
  exact (Eq.symm (derived1 y y x))
#print axioms c1095_6_prove

theorem c6_2034_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2034 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2034_prove

theorem c1095_2034_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L2034 A op) := fun A op h => c6_2034_prove A op (c1095_6_prove A op h)
#print axioms c1095_2034_prove

theorem c6_652_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L652 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_652_prove

theorem c1095_652_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L652 A op) := fun A op h => c6_652_prove A op (c1095_6_prove A op h)
#print axioms c1095_652_prove

theorem c6_3048_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3048 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3048_prove

theorem c1095_3048_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L3048 A op) := fun A op h => c6_3048_prove A op (c1095_6_prove A op h)
#print axioms c1095_3048_prove

theorem c6_4143_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4143 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4143_prove

theorem c1095_4143_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L4143 A op) := fun A op h => c6_4143_prove A op (c1095_6_prove A op h)
#print axioms c1095_4143_prove

theorem c6_255_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L255 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_255_prove

theorem c1095_255_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L255 A op) := fun A op h => c6_255_prove A op (c1095_6_prove A op h)
#print axioms c1095_255_prove

theorem c6_3273_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3273 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3273_prove

theorem c1095_3273_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L3273 A op) := fun A op h => c6_3273_prove A op (c1095_6_prove A op h)
#print axioms c1095_3273_prove

theorem c6_1570_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1570 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1570_prove

theorem c1095_1570_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L1570 A op) := fun A op h => c6_1570_prove A op (c1095_6_prove A op h)
#print axioms c1095_1570_prove

theorem c6_929_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L929 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_929_prove

theorem c1095_929_prove : (∀ (A : Type) (op : A → A → A), L1095 A op → L929 A op) := fun A op h => c6_929_prove A op (c1095_6_prove A op h)
#print axioms c1095_929_prove
