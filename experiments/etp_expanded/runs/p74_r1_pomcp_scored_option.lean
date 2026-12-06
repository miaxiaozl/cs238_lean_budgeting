import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L513 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op y (op y x))))
def L1531 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op y (op z x)))
def L1552 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x (op x x)))
def L1580 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op y (op z w)))
def L1766 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op x z) w))
def L2812 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op z z)) x)
def L4177 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op y z) x) w)
def L4319 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op x (op z w))
def L4479 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op (op y x) x)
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

theorem c1580_6_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p (op p p))) := h p p p p
    have step1 : q = (op (op p p) (op p (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1580_6_prove

theorem c6_2812_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2812 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2812_prove

theorem c1580_2812_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L2812 A op) := fun A op h => c6_2812_prove A op (c1580_6_prove A op h)
#print axioms c1580_2812_prove

theorem c6_1531_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1531 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1531_prove

theorem c1580_1531_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L1531 A op) := fun A op h => c6_1531_prove A op (c1580_6_prove A op h)
#print axioms c1580_1531_prove

theorem c6_4177_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4177 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4177_prove

theorem c1580_4177_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L4177 A op) := fun A op h => c6_4177_prove A op (c1580_6_prove A op h)
#print axioms c1580_4177_prove

theorem c6_513_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L513 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_513_prove

theorem c1580_513_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L513 A op) := fun A op h => c6_513_prove A op (c1580_6_prove A op h)
#print axioms c1580_513_prove

theorem c6_4319_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4319 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4319_prove

theorem c1580_4319_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L4319 A op) := fun A op h => c6_4319_prove A op (c1580_6_prove A op h)
#print axioms c1580_4319_prove

theorem c6_4479_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4479 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4479_prove

theorem c1580_4479_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L4479 A op) := fun A op h => c6_4479_prove A op (c1580_6_prove A op h)
#print axioms c1580_4479_prove

theorem c6_1766_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1766 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1766_prove

theorem c1580_1766_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L1766 A op) := fun A op h => c6_1766_prove A op (c1580_6_prove A op h)
#print axioms c1580_1766_prove

theorem c6_1552_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1552 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1552_prove

theorem c1580_1552_prove : (∀ (A : Type) (op : A → A → A), L1580 A op → L1552 A op) := fun A op h => c6_1552_prove A op (c1580_6_prove A op h)
#print axioms c1580_1552_prove
