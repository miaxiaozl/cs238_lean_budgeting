import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L536 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op y (op z (op w u))))
def L571 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op x x))))
def L656 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op z y) w)))
def L1008 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) (op z u)))
def L2237 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op (op y z) w) (op u v))
def L3086 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) z) x) y)
def L3190 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) x) w) z)
def L3303 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op z (op w w)))
def L4413 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op y z) z)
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

theorem c3190_6_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op (op p p) p) p) p) p) := h p p (op p p) p
    have step1 : p = (op (op (op (op p p) p) p) p) := h p p p p
    have step2 : (op (op (op (op (op p p) p) p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op p p) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step4 : (op (op (op p p) q) p) = (op (op p q) p) := congr (congrArg op step3) rfl
    have step5 : (op (op p p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step6 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.trans step5 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step7 : (op (op (op (op p p) p) q) p) = (op (op p q) p) := congr (congrArg op step6) rfl
    have step8 : p = (op (op (op (op p p) p) q) p) := h q p p p
    have step9 : (op (op (op (op p p) q) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step4 (Eq.symm step7)) (Eq.symm step8))) rfl
    have step10 : q = (op (op (op (op p p) q) p) p) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step9)) (Eq.symm step10))
  exact collapse _ _
#print axioms c3190_6_prove

theorem c6_4413_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4413 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4413_prove

theorem c3190_4413_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L4413 A op) := fun A op h => c6_4413_prove A op (c3190_6_prove A op h)
#print axioms c3190_4413_prove

theorem c6_536_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L536 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_536_prove

theorem c3190_536_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L536 A op) := fun A op h => c6_536_prove A op (c3190_6_prove A op h)
#print axioms c3190_536_prove

theorem c6_656_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L656 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_656_prove

theorem c3190_656_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L656 A op) := fun A op h => c6_656_prove A op (c3190_6_prove A op h)
#print axioms c3190_656_prove

theorem c6_3086_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3086 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3086_prove

theorem c3190_3086_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L3086 A op) := fun A op h => c6_3086_prove A op (c3190_6_prove A op h)
#print axioms c3190_3086_prove

theorem c6_571_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L571 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_571_prove

theorem c3190_571_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L571 A op) := fun A op h => c6_571_prove A op (c3190_6_prove A op h)
#print axioms c3190_571_prove

theorem c6_2237_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2237 A op) := by
  intro A op h u v w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2237_prove

theorem c3190_2237_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L2237 A op) := fun A op h => c6_2237_prove A op (c3190_6_prove A op h)
#print axioms c3190_2237_prove

theorem c6_3303_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3303 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3303_prove

theorem c3190_3303_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L3303 A op) := fun A op h => c6_3303_prove A op (c3190_6_prove A op h)
#print axioms c3190_3303_prove

theorem c6_1008_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1008 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1008_prove

theorem c3190_1008_prove : (∀ (A : Type) (op : A → A → A), L3190 A op → L1008 A op) := fun A op h => c6_1008_prove A op (c3190_6_prove A op h)
#print axioms c3190_1008_prove
