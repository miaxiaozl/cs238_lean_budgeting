import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L175 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z w))
def L703 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op x x) x)))
def L1977 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op x z))
def L2575 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) z)) x)
def L2829 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w y)) w)
def L3037 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) z) w)
def L3739 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op z x))
def L4473 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op (op x y) y)
def L4653 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) x) = (op (op z w) u)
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

theorem c175_703_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L703 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v4 v0 v0 v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 v0) v1)))
  have derived3 : ∀ v0 v1 v2 : A, v0 = (op v1 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived2 (op v0 v0) v0 v0 v1 v2))
  exact (derived3 x y (op y (op (op x x) x)))
#print axioms c175_703_prove

theorem c175_37_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L37 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v4 v0 v0 v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 v0) v1)))
  have derived3 : ∀ v0 v1 v2 : A, v0 = (op v1 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived2 (op v0 v0) v0 v0 v1 v2))
  exact (derived3 x (op y z) w)
#print axioms c175_37_prove

theorem c37_3037_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3037 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3037_prove

theorem c175_3037_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L3037 A op) := fun A op h => c37_3037_prove A op (c175_37_prove A op h)
#print axioms c175_3037_prove

theorem c37_2575_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L2575 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_2575_prove

theorem c175_2575_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L2575 A op) := fun A op h => c37_2575_prove A op (c175_37_prove A op h)
#print axioms c175_2575_prove

theorem c37_1977_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L1977 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_1977_prove

theorem c175_1977_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L1977 A op) := fun A op h => c37_1977_prove A op (c175_37_prove A op h)
#print axioms c175_1977_prove

theorem c37_4473_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L4473 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_4473_prove

theorem c175_4473_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L4473 A op) := fun A op h => c37_4473_prove A op (c175_37_prove A op h)
#print axioms c175_4473_prove

theorem c37_4653_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L4653 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_4653_prove

theorem c175_4653_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L4653 A op) := fun A op h => c37_4653_prove A op (c175_37_prove A op h)
#print axioms c175_4653_prove

theorem c37_2829_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L2829 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_2829_prove

theorem c175_2829_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L2829 A op) := fun A op h => c37_2829_prove A op (c175_37_prove A op h)
#print axioms c175_2829_prove

theorem c37_3739_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3739 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3739_prove

theorem c175_3739_prove : (∀ (A : Type) (op : A → A → A), L175 A op → L3739 A op) := fun A op h => c37_3739_prove A op (c175_37_prove A op h)
#print axioms c175_3739_prove
