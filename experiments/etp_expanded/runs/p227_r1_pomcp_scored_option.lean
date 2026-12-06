import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L199 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w y))
def L276 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) x)
def L2206 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) z) (op z w))
def L2230 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op w w))
def L2980 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z x)) y) w)
def L2991 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z y)) x) y)
def L3797 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z x) (op w x))
def L4096 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y y) z) x)
def L4364 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op y (op z x))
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

theorem c2206_7_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) (op p p)) := h p p p p
    have step1 : q = (op (op (op p p) p) (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2206_7_prove

theorem c7_276_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L276 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_276_prove

theorem c2206_276_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L276 A op) := fun A op h => c7_276_prove A op (c2206_7_prove A op h)
#print axioms c2206_276_prove

theorem c7_199_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L199 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_199_prove

theorem c2206_199_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L199 A op) := fun A op h => c7_199_prove A op (c2206_7_prove A op h)
#print axioms c2206_199_prove

theorem c7_2991_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2991 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2991_prove

theorem c2206_2991_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L2991 A op) := fun A op h => c7_2991_prove A op (c2206_7_prove A op h)
#print axioms c2206_2991_prove

theorem c7_3797_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3797 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3797_prove

theorem c2206_3797_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L3797 A op) := fun A op h => c7_3797_prove A op (c2206_7_prove A op h)
#print axioms c2206_3797_prove

theorem c7_2980_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2980 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2980_prove

theorem c2206_2980_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L2980 A op) := fun A op h => c7_2980_prove A op (c2206_7_prove A op h)
#print axioms c2206_2980_prove

theorem c7_4096_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4096 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4096_prove

theorem c2206_4096_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L4096 A op) := fun A op h => c7_4096_prove A op (c2206_7_prove A op h)
#print axioms c2206_4096_prove

theorem c7_2230_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2230 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2230_prove

theorem c2206_2230_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L2230 A op) := fun A op h => c7_2230_prove A op (c2206_7_prove A op h)
#print axioms c2206_2230_prove

theorem c7_4364_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4364 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4364_prove

theorem c2206_4364_prove : (∀ (A : Type) (op : A → A → A), L2206 A op → L4364 A op) := fun A op h => c7_4364_prove A op (c2206_7_prove A op h)
#print axioms c2206_4364_prove
