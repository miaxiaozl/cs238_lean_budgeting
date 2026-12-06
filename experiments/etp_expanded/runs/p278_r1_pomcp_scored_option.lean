import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L853 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op x y)))
def L967 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z y) (op y w)))
def L1105 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op z w)) y))
def L2046 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) y) (op z x))
def L2394 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op y w))) y)
def L2660 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op x x)) y)
def L4056 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w w)) z)
def L4145 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) z) x)
def L4388 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op (op y y) x)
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

theorem c2394_6_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op p (op p p))) p) := h p p p p
    have step1 : q = (op (op p (op p (op p p))) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2394_6_prove

theorem c6_853_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L853 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_853_prove

theorem c2394_853_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L853 A op) := fun A op h => c6_853_prove A op (c2394_6_prove A op h)
#print axioms c2394_853_prove

theorem c6_4056_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4056 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4056_prove

theorem c2394_4056_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L4056 A op) := fun A op h => c6_4056_prove A op (c2394_6_prove A op h)
#print axioms c2394_4056_prove

theorem c6_967_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L967 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_967_prove

theorem c2394_967_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L967 A op) := fun A op h => c6_967_prove A op (c2394_6_prove A op h)
#print axioms c2394_967_prove

theorem c6_1105_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1105 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1105_prove

theorem c2394_1105_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L1105 A op) := fun A op h => c6_1105_prove A op (c2394_6_prove A op h)
#print axioms c2394_1105_prove

theorem c6_2046_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2046 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2046_prove

theorem c2394_2046_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L2046 A op) := fun A op h => c6_2046_prove A op (c2394_6_prove A op h)
#print axioms c2394_2046_prove

theorem c6_4388_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4388 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4388_prove

theorem c2394_4388_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L4388 A op) := fun A op h => c6_4388_prove A op (c2394_6_prove A op h)
#print axioms c2394_4388_prove

theorem c6_4145_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4145 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4145_prove

theorem c2394_4145_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L4145 A op) := fun A op h => c6_4145_prove A op (c2394_6_prove A op h)
#print axioms c2394_4145_prove

theorem c6_2660_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2660 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2660_prove

theorem c2394_2660_prove : (∀ (A : Type) (op : A → A → A), L2394 A op → L2660 A op) := fun A op h => c6_2660_prove A op (c2394_6_prove A op h)
#print axioms c2394_2660_prove
