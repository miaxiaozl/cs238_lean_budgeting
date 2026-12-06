import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L89 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y w)))
def L305 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) w)
def L576 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op y y))))
def L881 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x y) (op x z)))
def L954 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z x) (op z w)))
def L1123 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op y y)) y))
def L2122 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) z) (op w w))
def L2907 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x x)) z) z)
def L3242 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) w) x)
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

theorem c576_6_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h p p p
    have step1 : q = (op p (op p (op p (op p p)))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c576_6_prove

theorem c6_1123_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1123 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1123_prove

theorem c576_1123_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L1123 A op) := fun A op h => c6_1123_prove A op (c576_6_prove A op h)
#print axioms c576_1123_prove

theorem c6_305_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L305 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_305_prove

theorem c576_305_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L305 A op) := fun A op h => c6_305_prove A op (c576_6_prove A op h)
#print axioms c576_305_prove

theorem c6_3242_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3242 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3242_prove

theorem c576_3242_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L3242 A op) := fun A op h => c6_3242_prove A op (c576_6_prove A op h)
#print axioms c576_3242_prove

theorem c6_881_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L881 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_881_prove

theorem c576_881_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L881 A op) := fun A op h => c6_881_prove A op (c576_6_prove A op h)
#print axioms c576_881_prove

theorem c6_89_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L89 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_89_prove

theorem c576_89_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L89 A op) := fun A op h => c6_89_prove A op (c576_6_prove A op h)
#print axioms c576_89_prove

theorem c6_2907_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2907 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2907_prove

theorem c576_2907_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L2907 A op) := fun A op h => c6_2907_prove A op (c576_6_prove A op h)
#print axioms c576_2907_prove

theorem c6_2122_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2122 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2122_prove

theorem c576_2122_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L2122 A op) := fun A op h => c6_2122_prove A op (c576_6_prove A op h)
#print axioms c576_2122_prove

theorem c6_954_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L954 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_954_prove

theorem c576_954_prove : (∀ (A : Type) (op : A → A → A), L576 A op → L954 A op) := fun A op h => c6_954_prove A op (c576_6_prove A op h)
#print axioms c576_954_prove
