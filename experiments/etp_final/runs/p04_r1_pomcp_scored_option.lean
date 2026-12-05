import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L62 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op x x)))
def L301 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) z) w)
def L463 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op x (op x x))))
def L624 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op (op y y) z)))
def L869 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x x) (op x x)))
def L888 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x y) (op z w)))
def L921 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y y) (op y z)))
def L1144 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op z w)) w))
def L2777 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op x y)) w)
def L3112 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y x) y) x) x)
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

theorem c1144_37_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L37 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p (op p p)) p)) := h p p p p
    have step1 : q = (op p (op (op p (op p p)) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1144_37_prove

theorem c37_463_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L463 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_463_prove

theorem c1144_463_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L463 A op) := fun A op h => c37_463_prove A op (c1144_37_prove A op h)
#print axioms c1144_463_prove

theorem c37_921_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L921 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_921_prove

theorem c1144_921_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L921 A op) := fun A op h => c37_921_prove A op (c1144_37_prove A op h)
#print axioms c1144_921_prove

theorem c37_869_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L869 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_869_prove

theorem c1144_869_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L869 A op) := fun A op h => c37_869_prove A op (c1144_37_prove A op h)
#print axioms c1144_869_prove

theorem c37_624_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L624 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_624_prove

theorem c1144_624_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L624 A op) := fun A op h => c37_624_prove A op (c1144_37_prove A op h)
#print axioms c1144_624_prove

theorem c37_2777_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L2777 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_2777_prove

theorem c1144_2777_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L2777 A op) := fun A op h => c37_2777_prove A op (c1144_37_prove A op h)
#print axioms c1144_2777_prove

theorem c37_888_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L888 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_888_prove

theorem c1144_888_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L888 A op) := fun A op h => c37_888_prove A op (c1144_37_prove A op h)
#print axioms c1144_888_prove

theorem c37_301_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L301 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_301_prove

theorem c1144_301_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L301 A op) := fun A op h => c37_301_prove A op (c1144_37_prove A op h)
#print axioms c1144_301_prove

theorem c37_3112_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3112 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3112_prove

theorem c1144_3112_prove : (∀ (A : Type) (op : A → A → A), L1144 A op → L3112 A op) := fun A op h => c37_3112_prove A op (c1144_37_prove A op h)
#print axioms c1144_3112_prove
