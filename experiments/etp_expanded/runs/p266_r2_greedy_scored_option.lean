import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L217 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y z)) w)
def L518 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op y (op z z))))
def L2107 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) (op x x))
def L2197 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op x z))
def L2500 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x x) z)) y)
def L2661 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op x x)) z)
def L3776 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op z x))
def L3783 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) (op w w))
def L3796 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z x) (op z w))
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

theorem c6_2197_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2197 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2197_prove

theorem c2_217_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L217 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_217_prove

theorem c2_2661_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2661 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2661_prove

theorem c6_3776_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3776 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3776_prove

theorem c2_518_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L518 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_518_prove

theorem c2_3796_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3796 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3796_prove

theorem c2_3776_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3776 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3776_prove

theorem c6_217_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L217 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_217_prove

theorem c44_3776_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3776 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op y z) (op z x))
#print axioms c44_3776_prove

theorem c6_2661_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2661 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2661_prove

theorem c6_3796_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3796 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3796_prove

theorem c6_518_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L518 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_518_prove

theorem c2_2107_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2107 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2107_prove

theorem c6_3783_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3783 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3783_prove

theorem c6_2107_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2107 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2107_prove

theorem c44_3783_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3783 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op y z) (op w w))
#print axioms c44_3783_prove

theorem c44_3796_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3796 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z x) (op z w))
#print axioms c44_3796_prove

theorem c2_3783_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3783 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3783_prove

theorem c2_2197_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2197 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2197_prove
