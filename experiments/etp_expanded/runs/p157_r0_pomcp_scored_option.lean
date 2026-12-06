import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L179 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op y x))
def L1029 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x (op y y)) y))
def L1379 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z y) w) y))
def L1423 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) u) w))
def L1976 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op x y))
def L2004 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z z)) (op w x))
def L2273 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op z x))) x)
def L3340 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op z (op w w)))
def L3379 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x (op x x)))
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

theorem c1379_2273_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L2273 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1379_2273_prove

theorem c1379_5_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L5 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1379_5_prove

theorem c5_179_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L179 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op y x) (op y y)))) (Eq.symm (h x y)))))
#print axioms c5_179_prove

theorem c1379_179_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L179 A op) := fun A op h => c5_179_prove A op (c1379_5_prove A op h)
#print axioms c1379_179_prove

theorem c5_2004_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2004 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op w x) (op y (op z z))))) (Eq.symm (h x w)))))
#print axioms c5_2004_prove

theorem c1379_2004_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L2004 A op) := fun A op h => c5_2004_prove A op (c1379_5_prove A op h)
#print axioms c1379_2004_prove

theorem c1379_7_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op (op p p) p) p)) := h p p p p
    have step1 : q = (op p (op (op (op p p) p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1379_7_prove

theorem c7_1423_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1423 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1423_prove

theorem c1379_1423_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L1423 A op) := fun A op h => c7_1423_prove A op (c1379_7_prove A op h)
#print axioms c1379_1423_prove

theorem c7_1029_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1029 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1029_prove

theorem c1379_1029_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L1029 A op) := fun A op h => c7_1029_prove A op (c1379_7_prove A op h)
#print axioms c1379_1029_prove

theorem c7_3379_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3379 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3379_prove

theorem c1379_3379_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L3379 A op) := fun A op h => c7_3379_prove A op (c1379_7_prove A op h)
#print axioms c1379_3379_prove

theorem c7_1976_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1976 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1976_prove

theorem c1379_1976_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L1976 A op) := fun A op h => c7_1976_prove A op (c1379_7_prove A op h)
#print axioms c1379_1976_prove

theorem c7_3340_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3340 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3340_prove

theorem c1379_3340_prove : (∀ (A : Type) (op : A → A → A), L1379 A op → L3340 A op) := fun A op h => c7_3340_prove A op (c1379_7_prove A op h)
#print axioms c1379_3340_prove
