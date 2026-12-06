import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L1350 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z x) x) y))
def L1513 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z (op w w)))
def L1709 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op z z) x))
def L1749 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z z) w))
def L2287 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y (op z w))) z)
def L2785 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op x w)) w)
def L2984 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z x)) z) w)
def L3650 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w w) z))
def L4372 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op z (op w y))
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

theorem c2785_2_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L2 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v2 v1) v0 v0 v0)))) (Eq.symm (h v1 v2 (op v0 v0) (op v0 (op v2 v1)))))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 (op (op v0 v0) (op v0 v0)) v0 v1))
  exact (derived4 x y)
#print axioms c2785_2_prove

theorem c2_2984_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2984 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2984_prove

theorem c2785_2984_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L2984 A op) := fun A op h => c2_2984_prove A op (c2785_2_prove A op h)
#print axioms c2785_2984_prove

theorem c2_1350_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1350 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1350_prove

theorem c2785_1350_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L1350 A op) := fun A op h => c2_1350_prove A op (c2785_2_prove A op h)
#print axioms c2785_1350_prove

theorem c2_3650_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3650 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3650_prove

theorem c2785_3650_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L3650 A op) := fun A op h => c2_3650_prove A op (c2785_2_prove A op h)
#print axioms c2785_3650_prove

theorem c2_4372_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4372 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4372_prove

theorem c2785_4372_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L4372 A op) := fun A op h => c2_4372_prove A op (c2785_2_prove A op h)
#print axioms c2785_4372_prove

theorem c2_2287_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2287 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2287_prove

theorem c2785_2287_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L2287 A op) := fun A op h => c2_2287_prove A op (c2785_2_prove A op h)
#print axioms c2785_2287_prove

theorem c2_1513_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1513 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1513_prove

theorem c2785_1513_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L1513 A op) := fun A op h => c2_1513_prove A op (c2785_2_prove A op h)
#print axioms c2785_1513_prove

theorem c2_1709_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1709 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1709_prove

theorem c2785_1709_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L1709 A op) := fun A op h => c2_1709_prove A op (c2785_2_prove A op h)
#print axioms c2785_1709_prove

theorem c2_1749_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1749 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1749_prove

theorem c2785_1749_prove : (∀ (A : Type) (op : A → A → A), L2785 A op → L1749 A op) := fun A op h => c2_1749_prove A op (c2785_2_prove A op h)
#print axioms c2785_1749_prove
