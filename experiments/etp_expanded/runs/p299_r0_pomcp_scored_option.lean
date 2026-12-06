import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L118 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x y) y))
def L1606 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op x w)))
def L1727 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op x z) w))
def L1842 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x y)) (op y z))
def L2561 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y z) z)) w)
def L2696 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) (op x x)) x)
def L3271 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op x (op y x)))
def L3533 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op z y) y))
def L4676 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) z) = (op (op x w) u)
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

theorem c1727_37_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L37 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v0) v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v0 v1 v2 v0)))) (Eq.symm (h (op (op v1 v0) v0) v2 v0 v2)))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 v0 (op (op v0 v0) v0) v1))
  exact (derived4 x (op (op y z) w))
#print axioms c1727_37_prove

theorem c37_1842_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L1842 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_1842_prove

theorem c1727_1842_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L1842 A op) := fun A op h => c37_1842_prove A op (c1727_37_prove A op h)
#print axioms c1727_1842_prove

theorem c37_3271_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3271 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3271_prove

theorem c1727_3271_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L3271 A op) := fun A op h => c37_3271_prove A op (c1727_37_prove A op h)
#print axioms c1727_3271_prove

theorem c37_118_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L118 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_118_prove

theorem c1727_118_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L118 A op) := fun A op h => c37_118_prove A op (c1727_37_prove A op h)
#print axioms c1727_118_prove

theorem c37_2561_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L2561 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_2561_prove

theorem c1727_2561_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L2561 A op) := fun A op h => c37_2561_prove A op (c1727_37_prove A op h)
#print axioms c1727_2561_prove

theorem c37_2696_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L2696 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_2696_prove

theorem c1727_2696_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L2696 A op) := fun A op h => c37_2696_prove A op (c1727_37_prove A op h)
#print axioms c1727_2696_prove

theorem c37_1606_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L1606 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_1606_prove

theorem c1727_1606_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L1606 A op) := fun A op h => c37_1606_prove A op (c1727_37_prove A op h)
#print axioms c1727_1606_prove

theorem c37_4676_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L4676 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_4676_prove

theorem c1727_4676_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L4676 A op) := fun A op h => c37_4676_prove A op (c1727_37_prove A op h)
#print axioms c1727_4676_prove

theorem c37_3533_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3533 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3533_prove

theorem c1727_3533_prove : (∀ (A : Type) (op : A → A → A), L1727 A op → L3533 A op) := fun A op h => c37_3533_prove A op (c1727_37_prove A op h)
#print axioms c1727_3533_prove
