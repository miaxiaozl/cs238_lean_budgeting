import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L237 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y z)) w)
def L363 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x y) z)
def L596 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op y w))))
def L1065 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op z z)) z))
def L1683 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op x x) z))
def L3072 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) x) z) y)
def L3325 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op x x)))
def L4040 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w x)) y)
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

theorem c4_3325_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3325 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op z (op x x)))))))
#print axioms c4_3325_prove

theorem c7_4040_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4040 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4040_prove

theorem c7_363_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L363 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_363_prove

theorem c7_45_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L45 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_45_prove

theorem c2_3325_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3325 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3325_prove

theorem c2_363_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L363 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_363_prove

theorem c7_3072_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3072 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3072_prove

theorem c2_4040_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4040 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4040_prove

theorem c7_237_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L237 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_237_prove

theorem c2_1065_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1065 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1065_prove

theorem c2_237_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L237 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_237_prove

theorem c4_363_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L363 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x))) (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) z))) (Eq.symm (h x y)))))
#print axioms c4_363_prove

theorem c4_3072_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3072 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op (op hole x) z) y)) (Eq.symm (h x y)))) (congrArg (fun hole => (op hole y)) (Eq.symm (h (op x x) z)))) (Eq.symm (h (op x x) y))) (Eq.symm (h x x)))))
#print axioms c4_3072_prove

theorem c7_1065_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1065 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1065_prove

theorem c2_45_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L45 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_45_prove

theorem c4_1065_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1065 A op) := by
  intro A op h x y z
  exact (h x (op (op y (op z z)) z))
#print axioms c4_1065_prove

theorem c2_596_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L596 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_596_prove

theorem c2_3072_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3072 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3072_prove

theorem c7_596_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L596 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_596_prove

theorem c7_3325_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3325 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3325_prove
