import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L697 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op z z) w)))
def L1066 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y (op z z)) w))
def L1071 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op x (op (op y (op z w)) u))
def L1089 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op y z)) y))
def L1156 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x z)) z))
def L1757 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op x x) z))
def L2117 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) (op z z))
def L2383 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op y x))) z)
def L2410 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op z w))) x)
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

theorem c1156_6_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op (op (op v0 (op v1 v0)) v0) (op v2 (op (op v0 (op v1 v0)) v0))) v0)))) (Eq.symm (h v2 v0 (op (op v0 (op v1 v0)) v0))))
  exact (Eq.symm (derived1 y y x))
#print axioms c1156_6_prove

theorem c6_697_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L697 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_697_prove

theorem c1156_697_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L697 A op) := fun A op h => c6_697_prove A op (c1156_6_prove A op h)
#print axioms c1156_697_prove

theorem c6_1757_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1757 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1757_prove

theorem c1156_1757_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L1757 A op) := fun A op h => c6_1757_prove A op (c1156_6_prove A op h)
#print axioms c1156_1757_prove

theorem c6_2383_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2383 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2383_prove

theorem c1156_2383_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L2383 A op) := fun A op h => c6_2383_prove A op (c1156_6_prove A op h)
#print axioms c1156_2383_prove

theorem c6_1066_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1066 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1066_prove

theorem c1156_1066_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L1066 A op) := fun A op h => c6_1066_prove A op (c1156_6_prove A op h)
#print axioms c1156_1066_prove

theorem c6_2117_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2117 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2117_prove

theorem c1156_2117_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L2117 A op) := fun A op h => c6_2117_prove A op (c1156_6_prove A op h)
#print axioms c1156_2117_prove

theorem c6_1071_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1071 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1071_prove

theorem c1156_1071_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L1071 A op) := fun A op h => c6_1071_prove A op (c1156_6_prove A op h)
#print axioms c1156_1071_prove

theorem c6_1089_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1089 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1089_prove

theorem c1156_1089_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L1089 A op) := fun A op h => c6_1089_prove A op (c1156_6_prove A op h)
#print axioms c1156_1089_prove

theorem c6_2410_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2410 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2410_prove

theorem c1156_2410_prove : (∀ (A : Type) (op : A → A → A), L1156 A op → L2410 A op) := fun A op h => c6_2410_prove A op (c1156_6_prove A op h)
#print axioms c1156_2410_prove
