import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L21 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z z))
def L214 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) x)
def L248 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) z)
def L629 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op (op x x) x)))
def L953 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) (op z z)))
def L996 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op x z)))
def L2146 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) (op x z))
def L3062 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x x) y) z) y)
def L3940 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z y)) z)
def L4252 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) z) x)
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

theorem c996_21_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L21 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v3 v1 (op (op v1 v2) v0) v2)))) (Eq.symm (h v0 (op v2 v3) v0 (op v1 v2))))
  have derived4 : ∀ v0 v1 v2 : A, v0 = (op v1 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 v0 (op (op v0 v0) (op v0 v0)) v1 v2))
  exact (derived4 x y (op z z))
#print axioms c996_21_prove

theorem c21_953_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L953 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_953_prove

theorem c996_953_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L953 A op) := fun A op h => c21_953_prove A op (c996_21_prove A op h)
#print axioms c996_953_prove

theorem c21_4252_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L4252 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_4252_prove

theorem c996_4252_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L4252 A op) := fun A op h => c21_4252_prove A op (c996_21_prove A op h)
#print axioms c996_4252_prove

theorem c21_3940_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L3940 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_3940_prove

theorem c996_3940_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L3940 A op) := fun A op h => c21_3940_prove A op (c996_21_prove A op h)
#print axioms c996_3940_prove

theorem c21_248_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L248 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_248_prove

theorem c996_248_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L248 A op) := fun A op h => c21_248_prove A op (c996_21_prove A op h)
#print axioms c996_248_prove

theorem c21_214_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L214 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_214_prove

theorem c996_214_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L214 A op) := fun A op h => c21_214_prove A op (c996_21_prove A op h)
#print axioms c996_214_prove

theorem c21_629_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L629 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_629_prove

theorem c996_629_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L629 A op) := fun A op h => c21_629_prove A op (c996_21_prove A op h)
#print axioms c996_629_prove

theorem c21_3062_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L3062 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_3062_prove

theorem c996_3062_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L3062 A op) := fun A op h => c21_3062_prove A op (c996_21_prove A op h)
#print axioms c996_3062_prove

theorem c21_2146_prove : (∀ (A : Type) (op : A → A → A), L21 A op → L2146 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c21_2146_prove

theorem c996_2146_prove : (∀ (A : Type) (op : A → A → A), L996 A op → L2146 A op) := fun A op h => c21_2146_prove A op (c996_21_prove A op h)
#print axioms c996_2146_prove
