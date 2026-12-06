import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L189 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op x w))
def L638 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op x z) w)))
def L804 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w z) w)))
def L1310 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op x z) w) w))
def L1975 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op x x))
def L2616 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z z) w)) w)
def L3840 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) (op x u))
def L4146 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) z) y)
def L4212 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) y) x)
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

theorem c189_20_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L20 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v0 v2 v3 v4)))) (Eq.symm (h (op v2 v0) (op v3 v4) v0 v1)))
  have derived3 : ∀ v0 v1 v2 : A, v0 = (op v1 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived2 v0 v0 (op v0 v0) v1 v2))
  exact (derived3 x y (op z y))
#print axioms c189_20_prove

theorem c20_1975_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1975 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1975_prove

theorem c189_1975_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L1975 A op) := fun A op h => c20_1975_prove A op (c189_20_prove A op h)
#print axioms c189_1975_prove

theorem c20_4146_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4146 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4146_prove

theorem c189_4146_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L4146 A op) := fun A op h => c20_4146_prove A op (c189_20_prove A op h)
#print axioms c189_4146_prove

theorem c20_1310_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1310 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1310_prove

theorem c189_1310_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L1310 A op) := fun A op h => c20_1310_prove A op (c189_20_prove A op h)
#print axioms c189_1310_prove

theorem c20_638_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L638 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_638_prove

theorem c189_638_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L638 A op) := fun A op h => c20_638_prove A op (c189_20_prove A op h)
#print axioms c189_638_prove

theorem c20_804_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L804 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_804_prove

theorem c189_804_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L804 A op) := fun A op h => c20_804_prove A op (c189_20_prove A op h)
#print axioms c189_804_prove

theorem c20_4212_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4212 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4212_prove

theorem c189_4212_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L4212 A op) := fun A op h => c20_4212_prove A op (c189_20_prove A op h)
#print axioms c189_4212_prove

theorem c20_2616_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L2616 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_2616_prove

theorem c189_2616_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L2616 A op) := fun A op h => c20_2616_prove A op (c189_20_prove A op h)
#print axioms c189_2616_prove

theorem c20_3840_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3840 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3840_prove

theorem c189_3840_prove : (∀ (A : Type) (op : A → A → A), L189 A op → L3840 A op) := fun A op h => c20_3840_prove A op (c189_20_prove A op h)
#print axioms c189_3840_prove
