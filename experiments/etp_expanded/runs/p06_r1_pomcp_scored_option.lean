import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L1720 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op x x) z))
def L2505 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x y) x)) z)
def L2586 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) x)) z)
def L2627 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) y)) u)
def L3433 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op x w)))
def L3558 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op y y) x))
def L4275 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op y (op y x))
def L4623 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) y) = (op (op z z) w)
def L4681 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op y w) x)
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

theorem c2627_2_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h p p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2627_2_prove

theorem c2_2505_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2505 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2505_prove

theorem c2627_2505_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L2505 A op) := fun A op h => c2_2505_prove A op (c2627_2_prove A op h)
#print axioms c2627_2505_prove

theorem c2_3433_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3433 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3433_prove

theorem c2627_3433_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L3433 A op) := fun A op h => c2_3433_prove A op (c2627_2_prove A op h)
#print axioms c2627_3433_prove

theorem c2_3558_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3558 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3558_prove

theorem c2627_3558_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L3558 A op) := fun A op h => c2_3558_prove A op (c2627_2_prove A op h)
#print axioms c2627_3558_prove

theorem c2_2586_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2586 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2586_prove

theorem c2627_2586_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L2586 A op) := fun A op h => c2_2586_prove A op (c2627_2_prove A op h)
#print axioms c2627_2586_prove

theorem c2_1720_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1720 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1720_prove

theorem c2627_1720_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L1720 A op) := fun A op h => c2_1720_prove A op (c2627_2_prove A op h)
#print axioms c2627_1720_prove

theorem c2_4275_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4275 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4275_prove

theorem c2627_4275_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L4275 A op) := fun A op h => c2_4275_prove A op (c2627_2_prove A op h)
#print axioms c2627_4275_prove

theorem c2_4681_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4681 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4681_prove

theorem c2627_4681_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L4681 A op) := fun A op h => c2_4681_prove A op (c2627_2_prove A op h)
#print axioms c2627_4681_prove

theorem c2_4623_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4623 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4623_prove

theorem c2627_4623_prove : (∀ (A : Type) (op : A → A → A), L2627 A op → L4623 A op) := fun A op h => c2_4623_prove A op (c2627_2_prove A op h)
#print axioms c2627_4623_prove
