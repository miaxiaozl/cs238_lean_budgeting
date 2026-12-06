import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L708 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op x y) z)))
def L1013 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) (op w u)))
def L1397 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z z) w) z))
def L1474 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op z (op w y)))
def L1585 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op y (op w u)))
def L1820 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w z) u))
def L3677 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y x) (op y x))
def L3804 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op x z))
def L4158 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op y x) y) y)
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

theorem c708_3677_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L3677 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v0 v1)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v0 hole))) (Eq.symm (h v1 (op v2 v0) v0)))) (Eq.symm (h v2 v0 (op (op v2 v0) (op (op v1 (op v2 v0)) v0)))))
  have derived2 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0))) (derived1 v0 (op (op v0 v0) v0) v1))
  exact (derived2 (op x x) (op (op y x) (op y x)))
#print axioms c708_3677_prove

theorem c22_3804_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L3804 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_3804_prove

theorem c708_7_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v0 v1)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v0 hole))) (Eq.symm (h v1 (op v2 v0) v0)))) (Eq.symm (h v2 v0 (op (op v2 v0) (op (op v1 (op v2 v0)) v0)))))
  have derived2 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0))) (derived1 v0 (op (op v0 v0) v0) v1))
  exact (derived2 x (op y z))
#print axioms c708_7_prove

theorem c7_1474_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1474 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1474_prove

theorem c708_1474_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L1474 A op) := fun A op h => c7_1474_prove A op (c708_7_prove A op h)
#print axioms c708_1474_prove

theorem c7_1820_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1820 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1820_prove

theorem c708_1820_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L1820 A op) := fun A op h => c7_1820_prove A op (c708_7_prove A op h)
#print axioms c708_1820_prove

theorem c7_1585_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1585 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1585_prove

theorem c708_1585_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L1585 A op) := fun A op h => c7_1585_prove A op (c708_7_prove A op h)
#print axioms c708_1585_prove

theorem c7_4158_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4158 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4158_prove

theorem c708_4158_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L4158 A op) := fun A op h => c7_4158_prove A op (c708_7_prove A op h)
#print axioms c708_4158_prove

theorem c7_3804_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3804 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3804_prove

theorem c708_3804_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L3804 A op) := fun A op h => c7_3804_prove A op (c708_7_prove A op h)
#print axioms c708_3804_prove

theorem c7_1397_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1397 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1397_prove

theorem c708_1397_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L1397 A op) := fun A op h => c7_1397_prove A op (c708_7_prove A op h)
#print axioms c708_1397_prove

theorem c7_1013_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1013 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1013_prove

theorem c708_1013_prove : (∀ (A : Type) (op : A → A → A), L708 A op → L1013 A op) := fun A op h => c7_1013_prove A op (c708_7_prove A op h)
#print axioms c708_1013_prove
