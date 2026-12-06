import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L796 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w y) x)))
def L958 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z x) (op w w)))
def L1551 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y y) (op z (op w u)))
def L1889 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x x)) (op y z))
def L2041 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) y) (op x y))
def L2889 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x (op y z)) y) w)
def L3091 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) z) y) z)
def L3272 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op x (op y y)))
def L3793 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op z x))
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

theorem c958_6_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) (op (op p p) (op p p)))) := h (op p p) p p p
    have step1 : p = (op (op p p) (op (op p p) (op p p))) := h p p (op p p) p
    have step2 : (op p (op (op p p) (op (op p p) (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op (op p p) (op (op q q) (op q q))) = (op p (op (op q q) (op q q))) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step4 : q = (op p (op (op q q) (op q q))) := h q q p q
    have step5 : (op p (op (op p p) (op (op q q) (op q q)))) = (op p q) := congr (congrArg op rfl) (Eq.trans step3 (Eq.symm step4))
    have step6 : p = (op p (op (op p p) (op (op q q) (op q q)))) := h (op q q) p p p
    have step7 : (op (op p q) (op p p)) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step5) (Eq.symm step6))) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step8 : (op p (op (op p q) (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step7 (Eq.symm step2)) (Eq.symm step0))
    have step9 : q = (op p (op (op p q) (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step8)) (Eq.symm step9))
  exact collapse _ _
#print axioms c958_6_prove

theorem c6_2889_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2889 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2889_prove

theorem c958_2889_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L2889 A op) := fun A op h => c6_2889_prove A op (c958_6_prove A op h)
#print axioms c958_2889_prove

theorem c6_1889_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1889 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1889_prove

theorem c958_1889_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L1889 A op) := fun A op h => c6_1889_prove A op (c958_6_prove A op h)
#print axioms c958_1889_prove

theorem c6_3091_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3091 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3091_prove

theorem c958_3091_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L3091 A op) := fun A op h => c6_3091_prove A op (c958_6_prove A op h)
#print axioms c958_3091_prove

theorem c6_796_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L796 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_796_prove

theorem c958_796_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L796 A op) := fun A op h => c6_796_prove A op (c958_6_prove A op h)
#print axioms c958_796_prove

theorem c6_3272_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3272 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3272_prove

theorem c958_3272_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L3272 A op) := fun A op h => c6_3272_prove A op (c958_6_prove A op h)
#print axioms c958_3272_prove

theorem c6_3793_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3793 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3793_prove

theorem c958_3793_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L3793 A op) := fun A op h => c6_3793_prove A op (c958_6_prove A op h)
#print axioms c958_3793_prove

theorem c6_2041_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2041 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2041_prove

theorem c958_2041_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L2041 A op) := fun A op h => c6_2041_prove A op (c958_6_prove A op h)
#print axioms c958_2041_prove

theorem c6_1551_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1551 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1551_prove

theorem c958_1551_prove : (∀ (A : Type) (op : A → A → A), L958 A op → L1551 A op) := fun A op h => c6_1551_prove A op (c958_6_prove A op h)
#print axioms c958_1551_prove
