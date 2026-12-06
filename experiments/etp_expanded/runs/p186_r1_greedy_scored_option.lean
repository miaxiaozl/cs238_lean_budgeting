import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L329 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z y))
def L776 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z x) z)))
def L1047 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op y x)) z))
def L1519 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op x (op y y)))
def L1592 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op y z)))
def L2365 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op x x))) y)
def L3178 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) x) x) z)
def L3405 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op z y)))
def L4373 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op z (op w u))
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

theorem c1592_6_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L6 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p (op p p))) := h p p p
    have step1 : q = (op (op p p) (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1592_6_prove

theorem c6_776_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L776 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_776_prove

theorem c1592_776_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L776 A op) := fun A op h => c6_776_prove A op (c1592_6_prove A op h)
#print axioms c1592_776_prove

theorem c6_3178_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3178 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3178_prove

theorem c1592_3178_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L3178 A op) := fun A op h => c6_3178_prove A op (c1592_6_prove A op h)
#print axioms c1592_3178_prove

theorem c6_329_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L329 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_329_prove

theorem c1592_329_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L329 A op) := fun A op h => c6_329_prove A op (c1592_6_prove A op h)
#print axioms c1592_329_prove

theorem c6_1047_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1047 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1047_prove

theorem c1592_1047_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L1047 A op) := fun A op h => c6_1047_prove A op (c1592_6_prove A op h)
#print axioms c1592_1047_prove

theorem c6_4373_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4373 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4373_prove

theorem c1592_4373_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L4373 A op) := fun A op h => c6_4373_prove A op (c1592_6_prove A op h)
#print axioms c1592_4373_prove

theorem c6_2365_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2365 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2365_prove

theorem c1592_2365_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L2365 A op) := fun A op h => c6_2365_prove A op (c1592_6_prove A op h)
#print axioms c1592_2365_prove

theorem c6_3405_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3405 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3405_prove

theorem c1592_3405_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L3405 A op) := fun A op h => c6_3405_prove A op (c1592_6_prove A op h)
#print axioms c1592_3405_prove

theorem c6_1519_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1519 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1519_prove

theorem c1592_1519_prove : (∀ (A : Type) (op : A → A → A), L1592 A op → L1519 A op) := fun A op h => c6_1519_prove A op (c1592_6_prove A op h)
#print axioms c1592_1519_prove
