import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L220 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x x)) z)
def L862 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op z z)))
def L1294 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op x y) z) w))
def L2149 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) (op y y))
def L2429 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op w z))) u)
def L2439 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op w u))) u)
def L2595 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z y) z)) w)
def L3053 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) x) y) y)
def L4363 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op y (op x w))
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

theorem c2595_7_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2595_7_prove

theorem c7_2429_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2429 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2429_prove

theorem c2595_2429_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L2429 A op) := fun A op h => c7_2429_prove A op (c2595_7_prove A op h)
#print axioms c2595_2429_prove

theorem c7_220_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L220 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_220_prove

theorem c2595_220_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L220 A op) := fun A op h => c7_220_prove A op (c2595_7_prove A op h)
#print axioms c2595_220_prove

theorem c7_2439_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2439 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2439_prove

theorem c2595_2439_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L2439 A op) := fun A op h => c7_2439_prove A op (c2595_7_prove A op h)
#print axioms c2595_2439_prove

theorem c7_4363_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4363 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4363_prove

theorem c2595_4363_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L4363 A op) := fun A op h => c7_4363_prove A op (c2595_7_prove A op h)
#print axioms c2595_4363_prove

theorem c7_862_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L862 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_862_prove

theorem c2595_862_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L862 A op) := fun A op h => c7_862_prove A op (c2595_7_prove A op h)
#print axioms c2595_862_prove

theorem c7_3053_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3053 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3053_prove

theorem c2595_3053_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L3053 A op) := fun A op h => c7_3053_prove A op (c2595_7_prove A op h)
#print axioms c2595_3053_prove

theorem c7_2149_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2149 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2149_prove

theorem c2595_2149_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L2149 A op) := fun A op h => c7_2149_prove A op (c2595_7_prove A op h)
#print axioms c2595_2149_prove

theorem c7_1294_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1294 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1294_prove

theorem c2595_1294_prove : (∀ (A : Type) (op : A → A → A), L2595 A op → L1294 A op) := fun A op h => c7_1294_prove A op (c2595_7_prove A op h)
#print axioms c2595_1294_prove
