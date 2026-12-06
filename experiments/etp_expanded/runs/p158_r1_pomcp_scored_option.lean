import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L127 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y y) x))
def L359 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op (op x x) x)
def L1022 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x (op x y)) x))
def L1269 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y z) z) w))
def L1782 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y z) z))
def L2596 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z y) w)) x)
def L2970 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y z)) w) z)
def L3231 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) x) u)
def L4644 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) x) = (op (op z x) w)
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

theorem c3231_7_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op (op p p) p) p) p) p) := h p p p (op p p) p
    have step1 : p = (op (op (op (op p p) p) p) p) := h p p p p p
    have step2 : (op (op (op (op (op p p) p) p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op p p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step4 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step5 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step6 : (op (op (op (op p p) p) p) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.trans step5 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step7 : p = (op (op (op (op p p) p) p) q) := h q p p p p
    have step8 : (op (op (op (op p p) p) q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step4 (Eq.symm step6)) (Eq.symm step7))) rfl
    have step9 : q = (op (op (op (op p p) p) q) p) := h p p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step8)) (Eq.symm step9))
  exact collapse _ _
#print axioms c3231_7_prove

theorem c7_1022_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1022 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1022_prove

theorem c3231_1022_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L1022 A op) := fun A op h => c7_1022_prove A op (c3231_7_prove A op h)
#print axioms c3231_1022_prove

theorem c7_1782_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1782 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1782_prove

theorem c3231_1782_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L1782 A op) := fun A op h => c7_1782_prove A op (c3231_7_prove A op h)
#print axioms c3231_1782_prove

theorem c7_127_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L127 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_127_prove

theorem c3231_127_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L127 A op) := fun A op h => c7_127_prove A op (c3231_7_prove A op h)
#print axioms c3231_127_prove

theorem c7_1269_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1269 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1269_prove

theorem c3231_1269_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L1269 A op) := fun A op h => c7_1269_prove A op (c3231_7_prove A op h)
#print axioms c3231_1269_prove

theorem c7_2970_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2970 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2970_prove

theorem c3231_2970_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L2970 A op) := fun A op h => c7_2970_prove A op (c3231_7_prove A op h)
#print axioms c3231_2970_prove

theorem c7_359_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L359 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_359_prove

theorem c3231_359_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L359 A op) := fun A op h => c7_359_prove A op (c3231_7_prove A op h)
#print axioms c3231_359_prove

theorem c7_4644_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4644 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4644_prove

theorem c3231_4644_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L4644 A op) := fun A op h => c7_4644_prove A op (c3231_7_prove A op h)
#print axioms c3231_4644_prove

theorem c7_2596_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2596 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2596_prove

theorem c3231_2596_prove : (∀ (A : Type) (op : A → A → A), L3231 A op → L2596 A op) := fun A op h => c7_2596_prove A op (c3231_7_prove A op h)
#print axioms c3231_2596_prove
