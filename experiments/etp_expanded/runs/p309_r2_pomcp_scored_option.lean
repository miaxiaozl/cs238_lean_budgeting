import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L160 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op y y))
def L867 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y z) (op w w)))
def L1240 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y x) x) z))
def L1452 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op y (op x y)))
def L2241 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x (op x y))) y)
def L2288 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y (op z w))) w)
def L2772 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x x)) z)
def L3371 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op z y)))
def L3734 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) (op x w))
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

theorem c2772_6_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L6 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v1)) v2) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op v1 v1)) v2)) (Eq.symm (h v0 v0 v2)))) (Eq.symm (h v1 (op (op v0 v2) (op v0 v0)) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v2 v2))))) (derived2 (op (op v0 (op v2 v2)) (op v0 v0)) v2 v1))
  exact (Eq.symm (derived3 y y x))
#print axioms c2772_6_prove

theorem c6_1240_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1240 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1240_prove

theorem c2772_1240_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L1240 A op) := fun A op h => c6_1240_prove A op (c2772_6_prove A op h)
#print axioms c2772_1240_prove

theorem c6_1452_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1452 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1452_prove

theorem c2772_1452_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L1452 A op) := fun A op h => c6_1452_prove A op (c2772_6_prove A op h)
#print axioms c2772_1452_prove

theorem c6_3371_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3371 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3371_prove

theorem c2772_3371_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L3371 A op) := fun A op h => c6_3371_prove A op (c2772_6_prove A op h)
#print axioms c2772_3371_prove

theorem c6_3734_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3734 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3734_prove

theorem c2772_3734_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L3734 A op) := fun A op h => c6_3734_prove A op (c2772_6_prove A op h)
#print axioms c2772_3734_prove

theorem c6_160_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L160 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_160_prove

theorem c2772_160_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L160 A op) := fun A op h => c6_160_prove A op (c2772_6_prove A op h)
#print axioms c2772_160_prove

theorem c6_2288_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2288 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2288_prove

theorem c2772_2288_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L2288 A op) := fun A op h => c6_2288_prove A op (c2772_6_prove A op h)
#print axioms c2772_2288_prove

theorem c6_2241_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2241 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2241_prove

theorem c2772_2241_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L2241 A op) := fun A op h => c6_2241_prove A op (c2772_6_prove A op h)
#print axioms c2772_2241_prove

theorem c6_867_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L867 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_867_prove

theorem c2772_867_prove : (∀ (A : Type) (op : A → A → A), L2772 A op → L867 A op) := fun A op h => c6_867_prove A op (c2772_6_prove A op h)
#print axioms c2772_867_prove
