import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L1007 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op z w)))
def L1062 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y (op z y)) w))
def L1311 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op x z) w) u))
def L2570 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z x) x)) w)
def L2779 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x z)) y)
def L3088 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x y) z) x) w)
def L3603 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y y) x))
def L4136 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op x y) z) w)
def L4245 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) x) w)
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

theorem c30_3088_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3088 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_3088_prove

theorem c1311_7_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 v1 (op (op v2 v0) v0) v0)))) (Eq.symm (h (op (op (op v1 v0) v0) v0) v0 v2 v0 v0)))
  exact (Eq.symm (derived1 y z x))
#print axioms c1311_7_prove

theorem c7_3603_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3603 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3603_prove

theorem c1311_3603_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L3603 A op) := fun A op h => c7_3603_prove A op (c1311_7_prove A op h)
#print axioms c1311_3603_prove

theorem c7_2570_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2570 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2570_prove

theorem c1311_2570_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L2570 A op) := fun A op h => c7_2570_prove A op (c1311_7_prove A op h)
#print axioms c1311_2570_prove

theorem c7_1062_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1062 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1062_prove

theorem c1311_1062_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L1062 A op) := fun A op h => c7_1062_prove A op (c1311_7_prove A op h)
#print axioms c1311_1062_prove

theorem c7_1007_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1007 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1007_prove

theorem c1311_1007_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L1007 A op) := fun A op h => c7_1007_prove A op (c1311_7_prove A op h)
#print axioms c1311_1007_prove

theorem c7_4136_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4136 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4136_prove

theorem c1311_4136_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L4136 A op) := fun A op h => c7_4136_prove A op (c1311_7_prove A op h)
#print axioms c1311_4136_prove

theorem c7_4245_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4245 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4245_prove

theorem c1311_4245_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L4245 A op) := fun A op h => c7_4245_prove A op (c1311_7_prove A op h)
#print axioms c1311_4245_prove

theorem c7_3088_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3088 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3088_prove

theorem c1311_3088_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L3088 A op) := fun A op h => c7_3088_prove A op (c1311_7_prove A op h)
#print axioms c1311_3088_prove

theorem c7_2779_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2779 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2779_prove

theorem c1311_2779_prove : (∀ (A : Type) (op : A → A → A), L1311 A op → L2779 A op) := fun A op h => c7_2779_prove A op (c1311_7_prove A op h)
#print axioms c1311_2779_prove
