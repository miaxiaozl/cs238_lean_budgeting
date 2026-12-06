import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L241 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z x)) w)
def L289 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) z) w)
def L408 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) z)
def L2047 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) y) (op z y))
def L2953 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y y)) z) y)
def L3219 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) z) z) y)
def L4223 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z y) w) w)
def L4371 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op z (op w x))
def L4457 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z y) y)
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

theorem c241_7_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v0 v2) v0 v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 y z x))
#print axioms c241_7_prove

theorem c7_4371_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4371 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4371_prove

theorem c241_4371_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L4371 A op) := fun A op h => c7_4371_prove A op (c241_7_prove A op h)
#print axioms c241_4371_prove

theorem c7_3219_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3219 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3219_prove

theorem c241_3219_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L3219 A op) := fun A op h => c7_3219_prove A op (c241_7_prove A op h)
#print axioms c241_3219_prove

theorem c7_408_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L408 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_408_prove

theorem c241_408_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L408 A op) := fun A op h => c7_408_prove A op (c241_7_prove A op h)
#print axioms c241_408_prove

theorem c7_4457_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4457 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4457_prove

theorem c241_4457_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L4457 A op) := fun A op h => c7_4457_prove A op (c241_7_prove A op h)
#print axioms c241_4457_prove

theorem c7_4223_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4223 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4223_prove

theorem c241_4223_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L4223 A op) := fun A op h => c7_4223_prove A op (c241_7_prove A op h)
#print axioms c241_4223_prove

theorem c7_289_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L289 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_289_prove

theorem c241_289_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L289 A op) := fun A op h => c7_289_prove A op (c241_7_prove A op h)
#print axioms c241_289_prove

theorem c7_2953_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2953 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2953_prove

theorem c241_2953_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L2953 A op) := fun A op h => c7_2953_prove A op (c241_7_prove A op h)
#print axioms c241_2953_prove

theorem c7_2047_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2047 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2047_prove

theorem c241_2047_prove : (∀ (A : Type) (op : A → A → A), L241 A op → L2047 A op) := fun A op h => c7_2047_prove A op (c241_7_prove A op h)
#print axioms c241_2047_prove
