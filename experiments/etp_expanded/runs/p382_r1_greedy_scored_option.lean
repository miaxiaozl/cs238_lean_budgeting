import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L682 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op y z) x)))
def L977 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) (op x x)))
def L1796 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op z y) w))
def L1878 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y z)) (op z w))
def L2412 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op z w))) z)
def L2456 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y x) x)) x)
def L2994 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z y)) y) x)
def L2997 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z y)) y) w)
def L3269 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op x (op x y)))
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

theorem c2997_2_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p (op p p)) p) p) := h p p p p
    have step1 : q = (op (op (op p (op p p)) p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2997_2_prove

theorem c2_2412_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2412 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2412_prove

theorem c2997_2412_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L2412 A op) := fun A op h => c2_2412_prove A op (c2997_2_prove A op h)
#print axioms c2997_2412_prove

theorem c2_2456_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2456 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2456_prove

theorem c2997_2456_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L2456 A op) := fun A op h => c2_2456_prove A op (c2997_2_prove A op h)
#print axioms c2997_2456_prove

theorem c2_1878_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1878 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1878_prove

theorem c2997_1878_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L1878 A op) := fun A op h => c2_1878_prove A op (c2997_2_prove A op h)
#print axioms c2997_1878_prove

theorem c2_977_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L977 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_977_prove

theorem c2997_977_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L977 A op) := fun A op h => c2_977_prove A op (c2997_2_prove A op h)
#print axioms c2997_977_prove

theorem c2_682_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L682 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_682_prove

theorem c2997_682_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L682 A op) := fun A op h => c2_682_prove A op (c2997_2_prove A op h)
#print axioms c2997_682_prove

theorem c2_2994_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2994 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2994_prove

theorem c2997_2994_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L2994 A op) := fun A op h => c2_2994_prove A op (c2997_2_prove A op h)
#print axioms c2997_2994_prove

theorem c2_3269_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3269 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3269_prove

theorem c2997_3269_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L3269 A op) := fun A op h => c2_3269_prove A op (c2997_2_prove A op h)
#print axioms c2997_3269_prove

theorem c2_1796_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1796 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1796_prove

theorem c2997_1796_prove : (∀ (A : Type) (op : A → A → A), L2997 A op → L1796 A op) := fun A op h => c2_1796_prove A op (c2997_2_prove A op h)
#print axioms c2997_1796_prove
