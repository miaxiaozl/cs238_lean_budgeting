import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L147 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) y))
def L490 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z (op y w))))
def L802 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w z) y)))
def L2141 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) y) (op z y))
def L2158 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) z) (op w z))
def L2179 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) (op x y))
def L3279 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op y (op x y)))
def L3423 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op z z)))
def L3771 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) (op x w))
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

theorem c147_2_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p p) p)) := h p p p p
    have step1 : q = (op p (op (op p p) p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c147_2_prove

theorem c2_490_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L490 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_490_prove

theorem c147_490_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L490 A op) := fun A op h => c2_490_prove A op (c147_2_prove A op h)
#print axioms c147_490_prove

theorem c2_802_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L802 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_802_prove

theorem c147_802_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L802 A op) := fun A op h => c2_802_prove A op (c147_2_prove A op h)
#print axioms c147_802_prove

theorem c2_2158_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2158 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2158_prove

theorem c147_2158_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L2158 A op) := fun A op h => c2_2158_prove A op (c147_2_prove A op h)
#print axioms c147_2158_prove

theorem c2_3423_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3423 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3423_prove

theorem c147_3423_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L3423 A op) := fun A op h => c2_3423_prove A op (c147_2_prove A op h)
#print axioms c147_3423_prove

theorem c2_3279_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3279 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3279_prove

theorem c147_3279_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L3279 A op) := fun A op h => c2_3279_prove A op (c147_2_prove A op h)
#print axioms c147_3279_prove

theorem c2_2179_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2179 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2179_prove

theorem c147_2179_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L2179 A op) := fun A op h => c2_2179_prove A op (c147_2_prove A op h)
#print axioms c147_2179_prove

theorem c2_3771_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3771 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3771_prove

theorem c147_3771_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L3771 A op) := fun A op h => c2_3771_prove A op (c147_2_prove A op h)
#print axioms c147_3771_prove

theorem c2_2141_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2141 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2141_prove

theorem c147_2141_prove : (∀ (A : Type) (op : A → A → A), L147 A op → L2141 A op) := fun A op h => c2_2141_prove A op (c147_2_prove A op h)
#print axioms c147_2141_prove
