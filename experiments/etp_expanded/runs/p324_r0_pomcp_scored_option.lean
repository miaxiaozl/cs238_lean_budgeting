import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L77 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op y z)))
def L925 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y y) (op z w)))
def L1888 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x x)) (op y y))
def L2346 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op y z))) w)
def L2633 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) w)) x)
def L2750 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op y z)) y)
def L2948 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y y)) x) z)
def L3421 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op z x)))
def L4500 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op z z) w)
def L4615 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op z x) y)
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

theorem c77_4615_prove : (∀ (A : Type) (op : A → A → A), L77 A op → L4615 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c77_4615_prove

theorem c7_2948_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2948 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2948_prove

theorem c2_2750_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2750 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2750_prove

theorem c77_925_prove : (∀ (A : Type) (op : A → A → A), L77 A op → L925 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c77_925_prove

theorem c77_2750_prove : (∀ (A : Type) (op : A → A → A), L77 A op → L2750 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c77_2750_prove

theorem c7_2633_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2633 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2633_prove

theorem c77_4500_prove : (∀ (A : Type) (op : A → A → A), L77 A op → L4500 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c77_4500_prove

theorem c2_2633_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2633 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2633_prove

theorem c2_4500_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4500 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4500_prove

theorem c77_2346_prove : (∀ (A : Type) (op : A → A → A), L77 A op → L2346 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c77_2346_prove

theorem c2_3421_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3421 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3421_prove

theorem c2_2948_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2948 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2948_prove

theorem c7_2750_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2750 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2750_prove

theorem c2_2346_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2346 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2346_prove

theorem c7_2346_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2346 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2346_prove

theorem c2_4615_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4615 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4615_prove

theorem c7_3421_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3421 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3421_prove

theorem c77_2633_prove : (∀ (A : Type) (op : A → A → A), L77 A op → L2633 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c77_2633_prove

theorem c77_3421_prove : (∀ (A : Type) (op : A → A → A), L77 A op → L3421 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c77_3421_prove

theorem c7_4500_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4500 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4500_prove

theorem c77_2948_prove : (∀ (A : Type) (op : A → A → A), L77 A op → L2948 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c77_2948_prove

theorem c2_925_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L925 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_925_prove

theorem c7_4615_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4615 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4615_prove

theorem c7_925_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L925 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_925_prove
