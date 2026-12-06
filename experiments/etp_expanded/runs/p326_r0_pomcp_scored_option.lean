import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L159 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op y x))
def L833 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) (op x y)))
def L1106 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op z w)) z))
def L1152 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x y)) z))
def L2313 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op z x))) w)
def L2814 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op z z)) z)
def L2916 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x y)) z) y)
def L2963 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y z)) y) w)
def L3880 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y (op x y)) x)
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

theorem c2963_2_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p (op p p)) p) p) := h p p p p
    have step1 : q = (op (op (op p (op p p)) p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2963_2_prove

theorem c2_2814_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2814 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2814_prove

theorem c2963_2814_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L2814 A op) := fun A op h => c2_2814_prove A op (c2963_2_prove A op h)
#print axioms c2963_2814_prove

theorem c2_833_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L833 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_833_prove

theorem c2963_833_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L833 A op) := fun A op h => c2_833_prove A op (c2963_2_prove A op h)
#print axioms c2963_833_prove

theorem c2_2916_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2916 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2916_prove

theorem c2963_2916_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L2916 A op) := fun A op h => c2_2916_prove A op (c2963_2_prove A op h)
#print axioms c2963_2916_prove

theorem c2_3880_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3880 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3880_prove

theorem c2963_3880_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L3880 A op) := fun A op h => c2_3880_prove A op (c2963_2_prove A op h)
#print axioms c2963_3880_prove

theorem c2_1152_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1152 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1152_prove

theorem c2963_1152_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L1152 A op) := fun A op h => c2_1152_prove A op (c2963_2_prove A op h)
#print axioms c2963_1152_prove

theorem c2_2313_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2313 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2313_prove

theorem c2963_2313_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L2313 A op) := fun A op h => c2_2313_prove A op (c2963_2_prove A op h)
#print axioms c2963_2313_prove

theorem c2_159_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L159 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_159_prove

theorem c2963_159_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L159 A op) := fun A op h => c2_159_prove A op (c2963_2_prove A op h)
#print axioms c2963_159_prove

theorem c2_1106_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1106 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1106_prove

theorem c2963_1106_prove : (∀ (A : Type) (op : A → A → A), L2963 A op → L1106 A op) := fun A op h => c2_1106_prove A op (c2963_2_prove A op h)
#print axioms c2963_1106_prove
