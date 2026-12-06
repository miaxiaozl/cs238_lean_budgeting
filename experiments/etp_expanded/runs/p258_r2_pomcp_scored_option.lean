import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L9 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x y))
def L420 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op y (op y y))))
def L766 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y z) y)))
def L1229 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op x y) x) y))
def L2305 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op y y))) z)
def L3047 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z w)) u) w)
def L3352 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y (op x x)))
def L3693 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y y) (op z w))
def L4231 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) y) z)
def L4303 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op z (op y x))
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

theorem c766_1229_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L1229 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op (op p p) p))) := h p p p
    have step1 : q = (op p (op p (op (op p p) p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c766_1229_prove

theorem c766_2305_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L2305 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op (op p p) p))) := h p p p
    have step1 : q = (op p (op p (op (op p p) p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c766_2305_prove

theorem c766_7_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op (op p p) p))) := h p p p
    have step1 : q = (op p (op p (op (op p p) p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c766_7_prove

theorem c7_3047_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3047 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3047_prove

theorem c766_3047_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L3047 A op) := fun A op h => c7_3047_prove A op (c766_7_prove A op h)
#print axioms c766_3047_prove

theorem c7_420_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L420 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_420_prove

theorem c766_420_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L420 A op) := fun A op h => c7_420_prove A op (c766_7_prove A op h)
#print axioms c766_420_prove

theorem c7_3693_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3693 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3693_prove

theorem c766_3693_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L3693 A op) := fun A op h => c7_3693_prove A op (c766_7_prove A op h)
#print axioms c766_3693_prove

theorem c7_4231_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4231 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4231_prove

theorem c766_4231_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L4231 A op) := fun A op h => c7_4231_prove A op (c766_7_prove A op h)
#print axioms c766_4231_prove

theorem c7_3352_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3352 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3352_prove

theorem c766_3352_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L3352 A op) := fun A op h => c7_3352_prove A op (c766_7_prove A op h)
#print axioms c766_3352_prove

theorem c7_4303_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4303 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4303_prove

theorem c766_4303_prove : (∀ (A : Type) (op : A → A → A), L766 A op → L4303 A op) := fun A op h => c7_4303_prove A op (c766_7_prove A op h)
#print axioms c766_4303_prove
