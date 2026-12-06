import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L215 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) y)
def L250 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) x)
def L277 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) y)
def L1099 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op z y)) w))
def L1218 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w u)) y))
def L1279 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x x) y) y))
def L1804 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op z w) w))
def L3760 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) (op x z))
def L3911 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op z w)) z)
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

theorem c6_1099_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1099 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1099_prove

theorem c2_1218_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1218 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1218_prove

theorem c2_1804_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1804 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1804_prove

theorem c6_250_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L250 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_250_prove

theorem c2_215_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L215 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_215_prove

theorem c7_1099_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1099 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1099_prove

theorem c7_1804_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1804 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1804_prove

theorem c2_3911_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3911 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3911_prove

theorem c7_1218_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1218 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1218_prove

theorem c2_250_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L250 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_250_prove

theorem c7_277_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L277 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_277_prove

theorem c6_1218_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1218 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1218_prove

theorem c7_250_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L250 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_250_prove

theorem c6_1804_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1804 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1804_prove

theorem c6_3911_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3911 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3911_prove

theorem c6_215_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L215 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_215_prove

theorem c2_277_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L277 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_277_prove

theorem c6_3760_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3760 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3760_prove

theorem c7_215_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L215 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_215_prove

theorem c6_277_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L277 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_277_prove

theorem c7_3760_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3760 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3760_prove

theorem c7_3911_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3911 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3911_prove

theorem c2_3760_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3760 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3760_prove

theorem c2_1099_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1099 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1099_prove
