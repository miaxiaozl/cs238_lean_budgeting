import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L429 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x (op y x))))
def L974 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z y) (op w z)))
def L2061 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) y) (op x y))
def L2598 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z y) w)) z)
def L2773 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op x x)) w)
def L3344 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x (op x z)))
def L3540 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op z w) x))
def L3662 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x x) (op y y))
def L4585 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) x) = (op (op x y) y)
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

theorem c974_4_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L4 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) (op p p))) := h p p p p
    have step1 : q = (op p (op (op p p) (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c974_4_prove

theorem c4_3662_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3662 A op) := by
  intro A op h x y
  exact (h (op x x) (op y y))
#print axioms c4_3662_prove

theorem c974_3662_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L3662 A op) := fun A op h => c4_3662_prove A op (c974_4_prove A op h)
#print axioms c974_3662_prove

theorem c4_4585_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L4585 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) x))) (Eq.symm (h x x))) (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) y))) (Eq.symm (h x y)))))
#print axioms c4_4585_prove

theorem c974_4585_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L4585 A op) := fun A op h => c4_4585_prove A op (c974_4_prove A op h)
#print axioms c974_4585_prove

theorem c4_3540_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3540 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op (op z w) x))))))
#print axioms c4_3540_prove

theorem c974_3540_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L3540 A op) := fun A op h => c4_3540_prove A op (c974_4_prove A op h)
#print axioms c974_3540_prove

theorem c4_2061_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2061 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x y) y) (op x y)))) (Eq.symm (h (op x y) y))) (Eq.symm (h x y)))))
#print axioms c4_2061_prove

theorem c974_2061_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L2061 A op) := fun A op h => c4_2061_prove A op (c974_4_prove A op h)
#print axioms c974_2061_prove

theorem c4_429_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L429 A op) := by
  intro A op h x y
  exact (h x (op y (op x (op y x))))
#print axioms c4_429_prove

theorem c974_429_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L429 A op) := fun A op h => c4_429_prove A op (c974_4_prove A op h)
#print axioms c974_429_prove

theorem c974_37_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L37 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) (op p p))) := h p p p p
    have step1 : q = (op p (op (op p p) (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c974_37_prove

theorem c37_3344_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3344 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3344_prove

theorem c974_3344_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L3344 A op) := fun A op h => c37_3344_prove A op (c974_37_prove A op h)
#print axioms c974_3344_prove

theorem c37_2598_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L2598 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_2598_prove

theorem c974_2598_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L2598 A op) := fun A op h => c37_2598_prove A op (c974_37_prove A op h)
#print axioms c974_2598_prove

theorem c37_2773_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L2773 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_2773_prove

theorem c974_2773_prove : (∀ (A : Type) (op : A → A → A), L974 A op → L2773 A op) := fun A op h => c37_2773_prove A op (c974_37_prove A op h)
#print axioms c974_2773_prove
