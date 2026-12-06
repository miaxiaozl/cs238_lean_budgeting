import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L383 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) w)
def L416 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op y (op x x))))
def L801 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w z) x)))
def L1584 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op y (op w w)))
def L2379 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op x w))) w)
def L3032 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) y) w)
def L3098 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x y) z) w) y)
def L3179 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) x) x) w)
def L4396 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op (op x x) y)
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

theorem c1584_7_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) (op p (op p p))) := h p p p p
    have step1 : q = (op (op p p) (op p (op p p))) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c1584_7_prove

theorem c7_2379_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2379 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2379_prove

theorem c1584_2379_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L2379 A op) := fun A op h => c7_2379_prove A op (c1584_7_prove A op h)
#print axioms c1584_2379_prove

theorem c7_416_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L416 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_416_prove

theorem c1584_416_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L416 A op) := fun A op h => c7_416_prove A op (c1584_7_prove A op h)
#print axioms c1584_416_prove

theorem c7_801_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L801 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_801_prove

theorem c1584_801_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L801 A op) := fun A op h => c7_801_prove A op (c1584_7_prove A op h)
#print axioms c1584_801_prove

theorem c7_3179_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3179 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3179_prove

theorem c1584_3179_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L3179 A op) := fun A op h => c7_3179_prove A op (c1584_7_prove A op h)
#print axioms c1584_3179_prove

theorem c7_383_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L383 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_383_prove

theorem c1584_383_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L383 A op) := fun A op h => c7_383_prove A op (c1584_7_prove A op h)
#print axioms c1584_383_prove

theorem c7_4396_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4396 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4396_prove

theorem c1584_4396_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L4396 A op) := fun A op h => c7_4396_prove A op (c1584_7_prove A op h)
#print axioms c1584_4396_prove

theorem c7_3032_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3032 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3032_prove

theorem c1584_3032_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L3032 A op) := fun A op h => c7_3032_prove A op (c1584_7_prove A op h)
#print axioms c1584_3032_prove

theorem c7_3098_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3098 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3098_prove

theorem c1584_3098_prove : (∀ (A : Type) (op : A → A → A), L1584 A op → L3098 A op) := fun A op h => c7_3098_prove A op (c1584_7_prove A op h)
#print axioms c1584_3098_prove
