import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L74 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op x z)))
def L747 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op x y) w)))
def L1568 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op x (op w u)))
def L1733 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op y y) z))
def L1833 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x x)) (op x y))
def L2282 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op z z))) y)
def L2888 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) y) z)
def L3125 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) z) x) w)
def L3888 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y (op y x)) y)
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

theorem c747_2_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L2 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 (op v2 v0))))) (Eq.symm (h (op (op v1 v0) v0) v2 v0 v0)))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 v0 (op v0 (op (op v0 v0) v0)) v1))
  exact (derived4 x y)
#print axioms c747_2_prove

theorem c2_74_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L74 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_74_prove

theorem c747_74_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L74 A op) := fun A op h => c2_74_prove A op (c747_2_prove A op h)
#print axioms c747_74_prove

theorem c2_1833_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1833 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1833_prove

theorem c747_1833_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L1833 A op) := fun A op h => c2_1833_prove A op (c747_2_prove A op h)
#print axioms c747_1833_prove

theorem c2_3125_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3125 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3125_prove

theorem c747_3125_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L3125 A op) := fun A op h => c2_3125_prove A op (c747_2_prove A op h)
#print axioms c747_3125_prove

theorem c2_3888_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3888 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3888_prove

theorem c747_3888_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L3888 A op) := fun A op h => c2_3888_prove A op (c747_2_prove A op h)
#print axioms c747_3888_prove

theorem c2_2282_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2282 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2282_prove

theorem c747_2282_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L2282 A op) := fun A op h => c2_2282_prove A op (c747_2_prove A op h)
#print axioms c747_2282_prove

theorem c2_2888_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2888 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2888_prove

theorem c747_2888_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L2888 A op) := fun A op h => c2_2888_prove A op (c747_2_prove A op h)
#print axioms c747_2888_prove

theorem c2_1568_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1568 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1568_prove

theorem c747_1568_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L1568 A op) := fun A op h => c2_1568_prove A op (c747_2_prove A op h)
#print axioms c747_1568_prove

theorem c2_1733_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1733 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1733_prove

theorem c747_1733_prove : (∀ (A : Type) (op : A → A → A), L747 A op → L1733 A op) := fun A op h => c2_1733_prove A op (c747_2_prove A op h)
#print axioms c747_1733_prove
