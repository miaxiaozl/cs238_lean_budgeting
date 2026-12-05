import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L32 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) y)
def L2673 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op y y)) y)
def L2691 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op z w)) x)
def L2710 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) (op y y)) y)
def L2803 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op y w)) u)
def L2833 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w z)) z)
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

theorem c2833_2803_prove : (∀ (A : Type) (op : A → A → A), L2833 A op → L2803 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) (op p p)) p) := h p p p p
    have step1 : q = (op (op (op p p) (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2833_2803_prove

theorem c2673_2691_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2673 A op → L2691 A op) := by
  intro claim
  exact (by unfold L2691; decide : ¬ L2691 Bool m6) (claim Bool m6 (by unfold L2673; decide))
#print axioms c2673_2691_disprove

theorem c2_2710_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2710 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2710_prove

theorem c2673_2710_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2673 A op → L2710 A op) := by
  intro claim
  exact (by unfold L2710; decide : ¬ L2710 Bool m12) (claim Bool m12 (by unfold L2673; decide))
#print axioms c2673_2710_disprove

theorem c32_2803_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L2803 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_2803_prove

theorem c2833_2691_prove : (∀ (A : Type) (op : A → A → A), L2833 A op → L2691 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) (op p p)) p) := h p p p p
    have step1 : q = (op (op (op p p) (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2833_2691_prove

theorem c32_2710_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L2710 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_2710_prove

theorem c2673_2803_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2673 A op → L2803 A op) := by
  intro claim
  exact (by unfold L2803; decide : ¬ L2803 Bool m6) (claim Bool m6 (by unfold L2673; decide))
#print axioms c2673_2803_disprove

theorem c32_2691_prove : (∀ (A : Type) (op : A → A → A), L32 A op → L2691 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p
    have step1 : q = (op (op p p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c32_2691_prove

theorem c2_2803_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2803 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2803_prove

theorem c2833_32_prove : (∀ (A : Type) (op : A → A → A), L2833 A op → L32 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) (op p p)) p) := h p p p p
    have step1 : q = (op (op (op p p) (op p p)) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2833_32_prove

theorem c2833_2710_prove : (∀ (A : Type) (op : A → A → A), L2833 A op → L2710 A op) := fun A op h => c32_2710_prove A op (c2833_32_prove A op h)
#print axioms c2833_2710_prove
