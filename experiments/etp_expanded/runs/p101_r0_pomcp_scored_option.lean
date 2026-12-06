import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L507 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op x (op z y))))
def L901 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x z) (op w x)))
def L2643 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op y (op (op z w) u)) v)
def L2764 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op z z)) w)
def L3249 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) u) z)
def L3523 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op y y) z))
def L4019 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op y w)) z)
def L4320 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op y (op x x))
def L4593 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) x) = (op (op y z) x)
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

theorem c2643_4320_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L4320 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h p p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2643_4320_prove

theorem c2643_2_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h p p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2643_2_prove

theorem c2643_7_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h p p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2643_7_prove

theorem c7_901_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L901 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_901_prove

theorem c2643_901_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L901 A op) := fun A op h => c7_901_prove A op (c2643_7_prove A op h)
#print axioms c2643_901_prove

theorem c7_2764_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2764 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2764_prove

theorem c2643_2764_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L2764 A op) := fun A op h => c7_2764_prove A op (c2643_7_prove A op h)
#print axioms c2643_2764_prove

theorem c7_4019_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4019 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4019_prove

theorem c2643_4019_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L4019 A op) := fun A op h => c7_4019_prove A op (c2643_7_prove A op h)
#print axioms c2643_4019_prove

theorem c7_3249_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3249 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3249_prove

theorem c2643_3249_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L3249 A op) := fun A op h => c7_3249_prove A op (c2643_7_prove A op h)
#print axioms c2643_3249_prove

theorem c7_507_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L507 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_507_prove

theorem c2643_507_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L507 A op) := fun A op h => c7_507_prove A op (c2643_7_prove A op h)
#print axioms c2643_507_prove

theorem c7_3523_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3523 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3523_prove

theorem c2643_3523_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L3523 A op) := fun A op h => c7_3523_prove A op (c2643_7_prove A op h)
#print axioms c2643_3523_prove

theorem c7_4593_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4593 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4593_prove

theorem c2643_4593_prove : (∀ (A : Type) (op : A → A → A), L2643 A op → L4593 A op) := fun A op h => c7_4593_prove A op (c2643_7_prove A op h)
#print axioms c2643_4593_prove
