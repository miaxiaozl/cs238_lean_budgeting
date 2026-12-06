import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L303 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) y)
def L965 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op y y)))
def L1319 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y x) z) y))
def L2026 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op w z))
def L2121 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) z) (op w z))
def L2254 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op x x))) y)
def L3225 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) z) w) w)
def L3278 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op y (op x x)))
def L4077 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op x y) z) y)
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

theorem c1319_6_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v0)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v0))) (Eq.symm (h v1 (op v0 v2) v0)))) (Eq.symm (h v2 v0 (op (op (op (op v0 v2) v1) v0) (op v0 v2)))))
  have derived3 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0))) (derived1 v0 (op (op v0 v0) v0) v1))
  exact (derived3 x (op y y))
#print axioms c1319_6_prove

theorem c6_2121_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2121 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2121_prove

theorem c1319_2121_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L2121 A op) := fun A op h => c6_2121_prove A op (c1319_6_prove A op h)
#print axioms c1319_2121_prove

theorem c6_2254_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2254 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2254_prove

theorem c1319_2254_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L2254 A op) := fun A op h => c6_2254_prove A op (c1319_6_prove A op h)
#print axioms c1319_2254_prove

theorem c6_4077_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4077 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4077_prove

theorem c1319_4077_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L4077 A op) := fun A op h => c6_4077_prove A op (c1319_6_prove A op h)
#print axioms c1319_4077_prove

theorem c6_303_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L303 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_303_prove

theorem c1319_303_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L303 A op) := fun A op h => c6_303_prove A op (c1319_6_prove A op h)
#print axioms c1319_303_prove

theorem c6_3278_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3278 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3278_prove

theorem c1319_3278_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L3278 A op) := fun A op h => c6_3278_prove A op (c1319_6_prove A op h)
#print axioms c1319_3278_prove

theorem c6_3225_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3225 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3225_prove

theorem c1319_3225_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L3225 A op) := fun A op h => c6_3225_prove A op (c1319_6_prove A op h)
#print axioms c1319_3225_prove

theorem c6_965_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L965 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_965_prove

theorem c1319_965_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L965 A op) := fun A op h => c6_965_prove A op (c1319_6_prove A op h)
#print axioms c1319_965_prove

theorem c6_2026_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2026 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2026_prove

theorem c1319_2026_prove : (∀ (A : Type) (op : A → A → A), L1319 A op → L2026 A op) := fun A op h => c6_2026_prove A op (c1319_6_prove A op h)
#print axioms c1319_2026_prove
