import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L733 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z z) z)))
def L1157 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op x z)) w))
def L1335 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op y z) x) w))
def L1348 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op y z) w) u))
def L1882 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y z)) (op w w))
def L1919 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x z)) (op w w))
def L2573 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) y)) z)
def L3000 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z y)) z) z)
def L3017 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) z) z)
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

theorem c1157_6_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op v0 (op v2 v0)) v0)))) (Eq.symm (h (op (op v0 (op v1 v0)) v0) v2 v0 v0)))
  exact (Eq.symm (derived1 y y x))
#print axioms c1157_6_prove

theorem c6_1348_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1348 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1348_prove

theorem c1157_1348_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L1348 A op) := fun A op h => c6_1348_prove A op (c1157_6_prove A op h)
#print axioms c1157_1348_prove

theorem c6_1882_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1882 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1882_prove

theorem c1157_1882_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L1882 A op) := fun A op h => c6_1882_prove A op (c1157_6_prove A op h)
#print axioms c1157_1882_prove

theorem c6_3017_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3017 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3017_prove

theorem c1157_3017_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L3017 A op) := fun A op h => c6_3017_prove A op (c1157_6_prove A op h)
#print axioms c1157_3017_prove

theorem c6_2573_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2573 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2573_prove

theorem c1157_2573_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L2573 A op) := fun A op h => c6_2573_prove A op (c1157_6_prove A op h)
#print axioms c1157_2573_prove

theorem c6_3000_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3000 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3000_prove

theorem c1157_3000_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L3000 A op) := fun A op h => c6_3000_prove A op (c1157_6_prove A op h)
#print axioms c1157_3000_prove

theorem c6_1335_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1335 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1335_prove

theorem c1157_1335_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L1335 A op) := fun A op h => c6_1335_prove A op (c1157_6_prove A op h)
#print axioms c1157_1335_prove

theorem c6_733_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L733 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_733_prove

theorem c1157_733_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L733 A op) := fun A op h => c6_733_prove A op (c1157_6_prove A op h)
#print axioms c1157_733_prove

theorem c6_1919_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1919 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1919_prove

theorem c1157_1919_prove : (∀ (A : Type) (op : A → A → A), L1157 A op → L1919 A op) := fun A op h => c6_1919_prove A op (c1157_6_prove A op h)
#print axioms c1157_1919_prove
