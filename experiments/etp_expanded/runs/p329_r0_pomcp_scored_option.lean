import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L501 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op x (op x y))))
def L969 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op z y)))
def L1028 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x (op y y)) x))
def L1897 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x y)) (op y x))
def L3321 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op y (op z x)))
def L3586 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x y) x))
def L3648 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w w) x))
def L3680 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y x) (op z x))
def L4337 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op z (op w w))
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

theorem c44_3321_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3321 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v0 v2))
  exact (derived1 x y (op y (op z x)))
#print axioms c44_3321_prove

theorem c20_969_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L969 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_969_prove

theorem c7_1897_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1897 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1897_prove

theorem c44_4337_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4337 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y x) z (op w w))
#print axioms c44_4337_prove

theorem c20_3680_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3680 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3680_prove

theorem c44_3648_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3648 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op (op w w) x))
#print axioms c44_3648_prove

theorem c7_3680_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3680 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3680_prove

theorem c7_3648_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3648 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3648_prove

theorem c7_3586_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3586 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3586_prove

theorem c7_969_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L969 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_969_prove

theorem c20_1897_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1897 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1897_prove

theorem c7_1028_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1028 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1028_prove

theorem c20_1028_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L1028 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_1028_prove

theorem c7_3321_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3321 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3321_prove

theorem c20_3586_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3586 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3586_prove

theorem c44_3680_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3680 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x x (op y x) (op z x))
#print axioms c44_3680_prove

theorem c44_3586_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3586 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op (op x y) x))
#print axioms c44_3586_prove

theorem c20_3648_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3648 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3648_prove

theorem c7_4337_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4337 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4337_prove

theorem c20_3321_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3321 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3321_prove

theorem c20_4337_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L4337 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_4337_prove
