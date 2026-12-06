import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L400 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) z)
def L1137 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op z z)) x))
def L1254 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y y) z) x))
def L1520 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op x (op y z)))
def L2324 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op z w))) z)
def L2340 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y (op y y))) x)
def L2650 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) (op y x)) y)
def L3380 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x (op x y)))
def L3440 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op z x)))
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

theorem c5_1137_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1137 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h x (op y (op z z)))))) (Eq.symm (h x y)))))
#print axioms c5_1137_prove

theorem c2_2650_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2650 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2650_prove

theorem c7_400_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L400 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_400_prove

theorem c5_3380_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3380 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op x (op x y)) z))) (Eq.symm (h (op x y) x))) (Eq.symm (h y x)))))
#print axioms c5_3380_prove

theorem c2_2324_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2324 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2324_prove

theorem c5_2340_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2340 A op) := by
  intro A op h x y
  exact (h x (op y (op y (op y y))))
#print axioms c5_2340_prove

theorem c7_2324_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2324 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2324_prove

theorem c7_2340_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2340 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2340_prove

theorem c5_1254_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1254 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h x (op (op y y) z))))) (Eq.symm (h x x)))))
#print axioms c5_1254_prove

theorem c7_3440_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3440 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3440_prove

theorem c7_2650_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2650 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2650_prove

theorem c2_400_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L400 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_400_prove

theorem c7_1254_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1254 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1254_prove

theorem c2_1254_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1254 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1254_prove

theorem c7_1137_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1137 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1137_prove

theorem c2_3440_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3440 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3440_prove

theorem c2_2340_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2340 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2340_prove

theorem c7_3380_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3380 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3380_prove

theorem c2_1137_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1137 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1137_prove

theorem c2_3380_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3380 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3380_prove
