import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L32 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) y)
def L1142 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op z w)) y))
def L1249 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op y y) x) y))
def L1299 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x z) y) x))
def L1643 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x x) (op (op y z) w))
def L2136 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) y) (op x z))
def L2400 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op z x))) z)
def L3482 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op (op y x) y))
def L3788 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z x) (op x w))
def L4583 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) x) = (op (op x x) y)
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

theorem c1142_32_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L32 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p (op p p)) p)) := h p p p p
    have step1 : q = (op p (op (op p (op p p)) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1142_32_prove

theorem c32_3482_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L3482 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_3482_prove

theorem c1142_3482_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L3482 A op) := fun A op h => c32_3482_prove A op (c1142_32_prove A op h)
#print axioms c1142_3482_prove

theorem c32_4583_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L4583 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_4583_prove

theorem c1142_4583_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L4583 A op) := fun A op h => c32_4583_prove A op (c1142_32_prove A op h)
#print axioms c1142_4583_prove

theorem c32_1643_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L1643 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_1643_prove

theorem c1142_1643_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L1643 A op) := fun A op h => c32_1643_prove A op (c1142_32_prove A op h)
#print axioms c1142_1643_prove

theorem c32_3788_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L3788 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_3788_prove

theorem c1142_3788_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L3788 A op) := fun A op h => c32_3788_prove A op (c1142_32_prove A op h)
#print axioms c1142_3788_prove

theorem c32_2400_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L2400 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_2400_prove

theorem c1142_2400_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L2400 A op) := fun A op h => c32_2400_prove A op (c1142_32_prove A op h)
#print axioms c1142_2400_prove

theorem c32_1249_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L1249 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_1249_prove

theorem c1142_1249_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L1249 A op) := fun A op h => c32_1249_prove A op (c1142_32_prove A op h)
#print axioms c1142_1249_prove

theorem c32_1299_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L1299 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_1299_prove

theorem c1142_1299_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L1299 A op) := fun A op h => c32_1299_prove A op (c1142_32_prove A op h)
#print axioms c1142_1299_prove

theorem c32_2136_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L2136 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_2136_prove

theorem c1142_2136_prove : (∀ (A : Type) (op : A → A → A), L1142 A op → L2136 A op) := fun A op h => c32_2136_prove A op (c1142_32_prove A op h)
#print axioms c1142_2136_prove
