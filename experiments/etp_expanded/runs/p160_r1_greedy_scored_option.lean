import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L519 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op y (op z w))))
def L918 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y y) (op x z)))
def L1132 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op z x)) w))
def L1567 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op x (op w w)))
def L1614 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op z y)))
def L1769 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op x w) z))
def L1807 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w x) y))
def L2386 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op y y))) y)
def L4689 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op w y) z)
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

theorem c1567_4689_prove : (∀ (A : Type) (op : A → A → A), L1567 A op → L4689 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) (op v2 v3)) = v2 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) (op v2 hole))) (Eq.symm (h v0 v3 v3 (op v0 v0))))) (Eq.symm (h (op v3 (op v0 v0)) v2 v0 v1)))
  have derived8 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v0 v2 v3 v4)))) (derived2 v0 v1 (op v3 v4) (op v2 (op v0 v0))))
  exact (derived8 x y z (op w y) z)
#print axioms c1567_4689_prove

theorem c7_918_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L918 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_918_prove

theorem c7_4689_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4689 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4689_prove

theorem c7_1769_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1769 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1769_prove

theorem c6_1132_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1132 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1132_prove

theorem c2_918_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L918 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_918_prove

theorem c6_1807_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1807 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1807_prove

theorem c6_1614_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1614 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1614_prove

theorem c2_4689_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4689 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4689_prove

theorem c7_1614_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1614 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1614_prove

theorem c2_1614_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1614 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1614_prove

theorem c6_2386_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2386 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2386_prove

theorem c6_4689_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4689 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4689_prove

theorem c2_1807_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1807 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1807_prove

theorem c2_519_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L519 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_519_prove

theorem c2_1769_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1769 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1769_prove

theorem c2_1132_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1132 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1132_prove

theorem c2_2386_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2386 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2386_prove

theorem c7_1132_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1132 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1132_prove

theorem c6_918_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L918 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_918_prove

theorem c7_2386_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2386 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2386_prove

theorem c6_519_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L519 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_519_prove

theorem c7_519_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L519 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_519_prove

theorem c7_1807_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1807 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1807_prove

theorem c6_1769_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1769 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1769_prove
