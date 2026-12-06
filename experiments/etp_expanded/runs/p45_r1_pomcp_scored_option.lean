import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L425 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op x (op y (op z w))))
def L1903 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x y)) (op z w))
def L2262 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y (op x z))) w)
def L2705 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op x z)) w)
def L2768 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op z w)) w)
def L3248 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) u) y)
def L3410 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y (op w z)))
def L3872 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x (op y y)) z)
def L4489 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op z x) x)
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

theorem c3248_7_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3248_7_prove

theorem c7_1903_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1903 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1903_prove

theorem c3248_1903_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L1903 A op) := fun A op h => c7_1903_prove A op (c3248_7_prove A op h)
#print axioms c3248_1903_prove

theorem c7_2705_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2705 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2705_prove

theorem c3248_2705_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L2705 A op) := fun A op h => c7_2705_prove A op (c3248_7_prove A op h)
#print axioms c3248_2705_prove

theorem c7_2262_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2262 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2262_prove

theorem c3248_2262_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L2262 A op) := fun A op h => c7_2262_prove A op (c3248_7_prove A op h)
#print axioms c3248_2262_prove

theorem c7_425_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L425 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_425_prove

theorem c3248_425_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L425 A op) := fun A op h => c7_425_prove A op (c3248_7_prove A op h)
#print axioms c3248_425_prove

theorem c7_2768_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2768 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2768_prove

theorem c3248_2768_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L2768 A op) := fun A op h => c7_2768_prove A op (c3248_7_prove A op h)
#print axioms c3248_2768_prove

theorem c7_4489_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4489 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4489_prove

theorem c3248_4489_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L4489 A op) := fun A op h => c7_4489_prove A op (c3248_7_prove A op h)
#print axioms c3248_4489_prove

theorem c7_3872_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3872 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3872_prove

theorem c3248_3872_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L3872 A op) := fun A op h => c7_3872_prove A op (c3248_7_prove A op h)
#print axioms c3248_3872_prove

theorem c7_3410_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3410 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3410_prove

theorem c3248_3410_prove : (∀ (A : Type) (op : A → A → A), L3248 A op → L3410 A op) := fun A op h => c7_3410_prove A op (c3248_7_prove A op h)
#print axioms c3248_3410_prove
