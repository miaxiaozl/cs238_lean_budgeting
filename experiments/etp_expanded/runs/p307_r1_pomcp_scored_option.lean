import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L550 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op x (op w y))))
def L1983 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op z x))
def L2364 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op x x))) x)
def L3015 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) z) x)
def L3063 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x x) y) z) z)
def L3165 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) z) y) z)
def L3204 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) y) z) w)
def L3206 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) y) w) y)
def L3259 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y (op x y)))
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

theorem c3165_2364_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L2364 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3165_2364_prove

theorem c3165_1983_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L1983 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3165_1983_prove

theorem c3165_5_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L5 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3165_5_prove

theorem c5_3015_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3015 A op) := by
  intro A op h x y z
  exact (h x (op (op y (op z z)) z))
#print axioms c5_3015_prove

theorem c3165_3015_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L3015 A op) := fun A op h => c5_3015_prove A op (c3165_5_prove A op h)
#print axioms c3165_3015_prove

theorem c3165_2_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3165_2_prove

theorem c2_3206_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3206 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3206_prove

theorem c3165_3206_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L3206 A op) := fun A op h => c2_3206_prove A op (c3165_2_prove A op h)
#print axioms c3165_3206_prove

theorem c2_550_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L550 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_550_prove

theorem c3165_550_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L550 A op) := fun A op h => c2_550_prove A op (c3165_2_prove A op h)
#print axioms c3165_550_prove

theorem c2_3063_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3063 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3063_prove

theorem c3165_3063_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L3063 A op) := fun A op h => c2_3063_prove A op (c3165_2_prove A op h)
#print axioms c3165_3063_prove

theorem c2_3259_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3259 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3259_prove

theorem c3165_3259_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L3259 A op) := fun A op h => c2_3259_prove A op (c3165_2_prove A op h)
#print axioms c3165_3259_prove

theorem c2_3204_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3204 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3204_prove

theorem c3165_3204_prove : (∀ (A : Type) (op : A → A → A), L3165 A op → L3204 A op) := fun A op h => c2_3204_prove A op (c3165_2_prove A op h)
#print axioms c3165_3204_prove
