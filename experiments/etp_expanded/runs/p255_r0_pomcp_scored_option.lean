import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L21 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z z))
def L308 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x y))
def L899 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op z z)))
def L1740 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op z x) z))
def L2000 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op z x))
def L2069 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) y) (op z w))
def L3070 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) x) y) z)
def L3129 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) z) y) w)
def L3897 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z x)) x)
def L4443 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op (op y x) y)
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

theorem c3129_21_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L21 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op (op p p) p) p) (op p p)) p) := h p p (op p p) p
    have step1 : p = (op (op (op (op p p) p) p) (op p p)) := h (op p p) p p p
    have step2 : (op (op (op (op (op p p) p) p) (op p p)) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op p q) = (op (op p p) q) := congr (congrArg op (Eq.trans step0 step2)) rfl
    have step4 : (op (op p p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step5 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step6 : (op (op (op (op p p) p) p) q) = (op (op p p) q) := congr (congrArg op step5) rfl
    have step7 : p = (op (op (op (op p p) p) p) q) := h q p p p
    have step8 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step3 (Eq.symm step6)) (Eq.symm step7))) rfl
    have step9 : (op (op (op p q) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step8 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step10 : (op (op (op (op p q) p) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step9 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step11 : q = (op (op (op (op p q) p) p) p) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step10)) (Eq.symm step11))
  exact collapse _ _
#print axioms c3129_21_prove

theorem c21_899_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L899 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_899_prove

theorem c3129_899_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L899 A op) := fun A op h => c21_899_prove A op (c3129_21_prove A op h)
#print axioms c3129_899_prove

theorem c21_2069_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L2069 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_2069_prove

theorem c3129_2069_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L2069 A op) := fun A op h => c21_2069_prove A op (c3129_21_prove A op h)
#print axioms c3129_2069_prove

theorem c21_308_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L308 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_308_prove

theorem c3129_308_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L308 A op) := fun A op h => c21_308_prove A op (c3129_21_prove A op h)
#print axioms c3129_308_prove

theorem c21_3070_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L3070 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_3070_prove

theorem c3129_3070_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L3070 A op) := fun A op h => c21_3070_prove A op (c3129_21_prove A op h)
#print axioms c3129_3070_prove

theorem c21_1740_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L1740 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_1740_prove

theorem c3129_1740_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L1740 A op) := fun A op h => c21_1740_prove A op (c3129_21_prove A op h)
#print axioms c3129_1740_prove

theorem c21_2000_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L2000 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_2000_prove

theorem c3129_2000_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L2000 A op) := fun A op h => c21_2000_prove A op (c3129_21_prove A op h)
#print axioms c3129_2000_prove

theorem c21_4443_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L4443 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_4443_prove

theorem c3129_4443_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L4443 A op) := fun A op h => c21_4443_prove A op (c3129_21_prove A op h)
#print axioms c3129_4443_prove

theorem c21_3897_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L3897 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_3897_prove

theorem c3129_3897_prove : (∀ (A : Type) (op : A → A → A), L3129 A op → L3897 A op) := fun A op h => c21_3897_prove A op (c3129_21_prove A op h)
#print axioms c3129_3897_prove
