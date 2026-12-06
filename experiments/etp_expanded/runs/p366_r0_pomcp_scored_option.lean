import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L527 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op z (op y w))))
def L617 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op (op x y) y)))
def L793 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w x) z)))
def L1018 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) (op u u)))
def L2987 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z x)) w) z)
def L3491 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op z x) x))
def L3549 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op x y) y))
def L3585 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op x x) w))
def L3676 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y x) (op x z))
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

theorem c1018_7_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) (op p p))) := h p p p p p
    have step1 : q = (op p (op (op p p) (op p p))) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1018_7_prove

theorem c7_3549_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3549 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3549_prove

theorem c1018_3549_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L3549 A op) := fun A op h => c7_3549_prove A op (c1018_7_prove A op h)
#print axioms c1018_3549_prove

theorem c7_793_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L793 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_793_prove

theorem c1018_793_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L793 A op) := fun A op h => c7_793_prove A op (c1018_7_prove A op h)
#print axioms c1018_793_prove

theorem c7_3491_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3491 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3491_prove

theorem c1018_3491_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L3491 A op) := fun A op h => c7_3491_prove A op (c1018_7_prove A op h)
#print axioms c1018_3491_prove

theorem c7_2987_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2987 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2987_prove

theorem c1018_2987_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L2987 A op) := fun A op h => c7_2987_prove A op (c1018_7_prove A op h)
#print axioms c1018_2987_prove

theorem c7_617_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L617 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_617_prove

theorem c1018_617_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L617 A op) := fun A op h => c7_617_prove A op (c1018_7_prove A op h)
#print axioms c1018_617_prove

theorem c7_527_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L527 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_527_prove

theorem c1018_527_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L527 A op) := fun A op h => c7_527_prove A op (c1018_7_prove A op h)
#print axioms c1018_527_prove

theorem c7_3676_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3676 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3676_prove

theorem c1018_3676_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L3676 A op) := fun A op h => c7_3676_prove A op (c1018_7_prove A op h)
#print axioms c1018_3676_prove

theorem c7_3585_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3585 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3585_prove

theorem c1018_3585_prove : (∀ (A : Type) (op : A → A → A), L1018 A op → L3585 A op) := fun A op h => c7_3585_prove A op (c1018_7_prove A op h)
#print axioms c1018_3585_prove
