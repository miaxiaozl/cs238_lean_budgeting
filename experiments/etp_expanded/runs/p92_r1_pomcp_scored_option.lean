import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L148 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) z))
def L676 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op (op y x) x)))
def L886 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x y) (op z y)))
def L1322 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op y y) x) x))
def L1429 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op x (op y y)))
def L1607 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op x u)))
def L2588 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) y)) x)
def L2729 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op z w)) y)
def L2931 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op x z)) w) x)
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

theorem c148_2_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) p)) := h p p p p
    have step1 : q = (op p (op (op p p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c148_2_prove

theorem c2_2931_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2931 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2931_prove

theorem c148_2931_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L2931 A op) := fun A op h => c2_2931_prove A op (c148_2_prove A op h)
#print axioms c148_2931_prove

theorem c2_2588_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2588 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2588_prove

theorem c148_2588_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L2588 A op) := fun A op h => c2_2588_prove A op (c148_2_prove A op h)
#print axioms c148_2588_prove

theorem c2_1429_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1429 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1429_prove

theorem c148_1429_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L1429 A op) := fun A op h => c2_1429_prove A op (c148_2_prove A op h)
#print axioms c148_1429_prove

theorem c2_1607_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1607 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1607_prove

theorem c148_1607_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L1607 A op) := fun A op h => c2_1607_prove A op (c148_2_prove A op h)
#print axioms c148_1607_prove

theorem c2_2729_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2729 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2729_prove

theorem c148_2729_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L2729 A op) := fun A op h => c2_2729_prove A op (c148_2_prove A op h)
#print axioms c148_2729_prove

theorem c2_676_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L676 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_676_prove

theorem c148_676_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L676 A op) := fun A op h => c2_676_prove A op (c148_2_prove A op h)
#print axioms c148_676_prove

theorem c2_1322_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1322 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1322_prove

theorem c148_1322_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L1322 A op) := fun A op h => c2_1322_prove A op (c148_2_prove A op h)
#print axioms c148_1322_prove

theorem c2_886_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L886 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_886_prove

theorem c148_886_prove : (∀ (A : Type) (op : A → A → A), L148 A op → L886 A op) := fun A op h => c2_886_prove A op (c148_2_prove A op h)
#print axioms c148_886_prove
