import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L732 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z z) y)))
def L1482 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op x (op y y)))
def L1788 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op y w) u))
def L2515 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) x)) z)
def L2638 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) u)) x)
def L3302 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op z (op w z)))
def L3639 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w y) y))
def L3917 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op x y)) x)
def L4678 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op y x) w)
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

theorem c37_732_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L732 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_732_prove

theorem c7_1482_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1482 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1482_prove

theorem c2515_6_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op (op v2 v1) v2))))) (Eq.symm (h v2 (op v0 (op (op v0 (op (op v2 v1) v2)) v0)) v1)))
  exact (Eq.symm (derived1 y y x))
#print axioms c2515_6_prove

theorem c6_3917_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3917 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3917_prove

theorem c2515_3917_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L3917 A op) := fun A op h => c6_3917_prove A op (c2515_6_prove A op h)
#print axioms c2515_3917_prove

theorem c6_1788_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1788 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1788_prove

theorem c2515_1788_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L1788 A op) := fun A op h => c6_1788_prove A op (c2515_6_prove A op h)
#print axioms c2515_1788_prove

theorem c6_4678_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4678 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4678_prove

theorem c2515_4678_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L4678 A op) := fun A op h => c6_4678_prove A op (c2515_6_prove A op h)
#print axioms c2515_4678_prove

theorem c6_3639_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3639 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3639_prove

theorem c2515_3639_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L3639 A op) := fun A op h => c6_3639_prove A op (c2515_6_prove A op h)
#print axioms c2515_3639_prove

theorem c6_732_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L732 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_732_prove

theorem c2515_732_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L732 A op) := fun A op h => c6_732_prove A op (c2515_6_prove A op h)
#print axioms c2515_732_prove

theorem c6_3302_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3302 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3302_prove

theorem c2515_3302_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L3302 A op) := fun A op h => c6_3302_prove A op (c2515_6_prove A op h)
#print axioms c2515_3302_prove

theorem c6_2638_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2638 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2638_prove

theorem c2515_2638_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L2638 A op) := fun A op h => c6_2638_prove A op (c2515_6_prove A op h)
#print axioms c2515_2638_prove

theorem c6_1482_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1482 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1482_prove

theorem c2515_1482_prove : (∀ (A : Type) (op : A → A → A), L2515 A op → L1482 A op) := fun A op h => c6_1482_prove A op (c2515_6_prove A op h)
#print axioms c2515_1482_prove
