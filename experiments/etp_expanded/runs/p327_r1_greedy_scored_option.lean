import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L271 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) x) y)
def L764 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op y y) w)))
def L838 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y x) (op z x)))
def L990 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z z) (op w y)))
def L1134 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op z y)) y))
def L1893 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x x)) (op z w))
def L2208 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) z) (op w y))
def L3542 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op z w) z))
def L4641 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) x) = (op (op y z) w)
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

theorem c2_4641_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4641 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4641_prove

theorem c2_990_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L990 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_990_prove

theorem c2_1893_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1893 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1893_prove

theorem c22_764_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L764 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_764_prove

theorem c7_4641_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4641 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4641_prove

theorem c22_1134_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L1134 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_1134_prove

theorem c22_838_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L838 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_838_prove

theorem c7_990_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L990 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_990_prove

theorem c2_838_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L838 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_838_prove

theorem c7_838_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L838 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_838_prove

theorem c22_2208_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L2208 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_2208_prove

theorem c22_990_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L990 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_990_prove

theorem c7_1134_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1134 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1134_prove

theorem c7_3542_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3542 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3542_prove

theorem c7_1893_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1893 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1893_prove

theorem c7_764_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L764 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_764_prove

theorem c7_2208_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2208 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2208_prove

theorem c2_764_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L764 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_764_prove

theorem c22_4641_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L4641 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_4641_prove

theorem c2_2208_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2208 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2208_prove

theorem c22_3542_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L3542 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_3542_prove

theorem c2_3542_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3542 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3542_prove

theorem c2_1134_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1134 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1134_prove

theorem c22_1893_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L1893 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_1893_prove
