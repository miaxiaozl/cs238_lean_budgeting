import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L982 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) (op y y)))
def L1189 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op z z)) y))
def L1288 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x y) y) x))
def L2542 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y y) x)) z)
def L3719 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x x) (op z z))
def L3945 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op z z)) w)
def L4264 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) u) z)
def L4405 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op (op y x) x)
def L4637 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op y x) z)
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

theorem c2542_7_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op (op (op v0 (op (op v0 v0) v0)) (op v0 (op (op v0 v0) v0))) v2))))) (Eq.symm (h v2 (op v0 (op (op v0 v0) v0)) v1)))
  exact (Eq.symm (derived1 y z x))
#print axioms c2542_7_prove

theorem c7_1189_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1189 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1189_prove

theorem c2542_1189_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L1189 A op) := fun A op h => c7_1189_prove A op (c2542_7_prove A op h)
#print axioms c2542_1189_prove

theorem c7_4264_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4264 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4264_prove

theorem c2542_4264_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L4264 A op) := fun A op h => c7_4264_prove A op (c2542_7_prove A op h)
#print axioms c2542_4264_prove

theorem c7_3719_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3719 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3719_prove

theorem c2542_3719_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L3719 A op) := fun A op h => c7_3719_prove A op (c2542_7_prove A op h)
#print axioms c2542_3719_prove

theorem c7_982_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L982 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_982_prove

theorem c2542_982_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L982 A op) := fun A op h => c7_982_prove A op (c2542_7_prove A op h)
#print axioms c2542_982_prove

theorem c7_4405_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4405 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4405_prove

theorem c2542_4405_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L4405 A op) := fun A op h => c7_4405_prove A op (c2542_7_prove A op h)
#print axioms c2542_4405_prove

theorem c7_4637_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4637 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4637_prove

theorem c2542_4637_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L4637 A op) := fun A op h => c7_4637_prove A op (c2542_7_prove A op h)
#print axioms c2542_4637_prove

theorem c7_1288_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1288 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1288_prove

theorem c2542_1288_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L1288 A op) := fun A op h => c7_1288_prove A op (c2542_7_prove A op h)
#print axioms c2542_1288_prove

theorem c7_3945_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3945 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3945_prove

theorem c2542_3945_prove : (∀ (A : Type) (op : A → A → A), L2542 A op → L3945 A op) := fun A op h => c7_3945_prove A op (c2542_7_prove A op h)
#print axioms c2542_3945_prove
