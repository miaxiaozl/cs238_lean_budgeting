import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L122 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) z))
def L557 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y (op x w))))
def L753 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op x w) y)))
def L1128 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op y z)) w))
def L1689 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op x z) z))
def L1726 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op x z) z))
def L2604 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z z) x)) w)
def L3241 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) z) u)
def L3479 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op x z) z))
def L3754 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y x) (op z x))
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

theorem c753_7_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v0))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 (op hole v0)))) (Eq.symm (h v0 v2 v3 v0)))) (Eq.symm (h (op v0 (op (op v2 v0) v3)) v3 v0 v1)))
  have derived4 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0))) (derived1 v0 v0 (op v0 v0) v1))
  exact (derived4 x (op y z))
#print axioms c753_7_prove

theorem c7_2604_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2604 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2604_prove

theorem c753_2604_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L2604 A op) := fun A op h => c7_2604_prove A op (c753_7_prove A op h)
#print axioms c753_2604_prove

theorem c7_1689_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1689 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1689_prove

theorem c753_1689_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L1689 A op) := fun A op h => c7_1689_prove A op (c753_7_prove A op h)
#print axioms c753_1689_prove

theorem c7_1726_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1726 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1726_prove

theorem c753_1726_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L1726 A op) := fun A op h => c7_1726_prove A op (c753_7_prove A op h)
#print axioms c753_1726_prove

theorem c7_557_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L557 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_557_prove

theorem c753_557_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L557 A op) := fun A op h => c7_557_prove A op (c753_7_prove A op h)
#print axioms c753_557_prove

theorem c7_3479_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3479 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3479_prove

theorem c753_3479_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L3479 A op) := fun A op h => c7_3479_prove A op (c753_7_prove A op h)
#print axioms c753_3479_prove

theorem c7_1128_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1128 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1128_prove

theorem c753_1128_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L1128 A op) := fun A op h => c7_1128_prove A op (c753_7_prove A op h)
#print axioms c753_1128_prove

theorem c7_3241_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3241 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3241_prove

theorem c753_3241_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L3241 A op) := fun A op h => c7_3241_prove A op (c753_7_prove A op h)
#print axioms c753_3241_prove

theorem c7_3754_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3754 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3754_prove

theorem c753_3754_prove : (∀ (A : Type) (op : A → A → A), L753 A op → L3754 A op) := fun A op h => c7_3754_prove A op (c753_7_prove A op h)
#print axioms c753_3754_prove
