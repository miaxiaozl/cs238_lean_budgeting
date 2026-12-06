import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L32 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) y)
def L382 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) z)
def L1382 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z y) w) u))
def L1540 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z (op y y)))
def L1725 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op x z) y))
def L3314 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op x (op z w)))
def L3513 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op x y) z))
def L4073 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x y) y) x)
def L4389 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op (op y y) y)
def L4468 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y x)) = (op (op z w) u)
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

theorem c1540_32_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L32 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p (op p p))) := h p p p
    have step1 : q = (op (op p p) (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1540_32_prove

theorem c32_4073_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L4073 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_4073_prove

theorem c1540_4073_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L4073 A op) := fun A op h => c32_4073_prove A op (c1540_32_prove A op h)
#print axioms c1540_4073_prove

theorem c32_382_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L382 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_382_prove

theorem c1540_382_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L382 A op) := fun A op h => c32_382_prove A op (c1540_32_prove A op h)
#print axioms c1540_382_prove

theorem c32_1382_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L1382 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_1382_prove

theorem c1540_1382_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L1382 A op) := fun A op h => c32_1382_prove A op (c1540_32_prove A op h)
#print axioms c1540_1382_prove

theorem c32_1725_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L1725 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_1725_prove

theorem c1540_1725_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L1725 A op) := fun A op h => c32_1725_prove A op (c1540_32_prove A op h)
#print axioms c1540_1725_prove

theorem c32_3513_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L3513 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_3513_prove

theorem c1540_3513_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L3513 A op) := fun A op h => c32_3513_prove A op (c1540_32_prove A op h)
#print axioms c1540_3513_prove

theorem c32_3314_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L3314 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_3314_prove

theorem c1540_3314_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L3314 A op) := fun A op h => c32_3314_prove A op (c1540_32_prove A op h)
#print axioms c1540_3314_prove

theorem c32_4389_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L4389 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_4389_prove

theorem c1540_4389_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L4389 A op) := fun A op h => c32_4389_prove A op (c1540_32_prove A op h)
#print axioms c1540_4389_prove

theorem c32_4468_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L4468 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_4468_prove

theorem c1540_4468_prove : (∀ (A : Type) (op : A → A → A), L1540 A op → L4468 A op) := fun A op h => c32_4468_prove A op (c1540_32_prove A op h)
#print axioms c1540_4468_prove
