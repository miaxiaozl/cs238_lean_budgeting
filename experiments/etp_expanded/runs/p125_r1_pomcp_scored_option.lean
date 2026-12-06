import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L68 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z x)))
def L206 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x y)) y)
def L582 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op z (op z w))))
def L765 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y z) x)))
def L907 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y x) (op x y)))
def L1737 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op y z) w))
def L2310 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op z x))) x)
def L3148 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) x) z) w)
def L3397 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op x y)))
def L3867 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x (op y x)) x)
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

theorem c3148_7_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op (op p p) (op p p)) p) p) p) := h p p (op p p) p
    have step1 : (op p p) = (op (op (op (op p p) (op p p)) p) p) := h p (op p p) p p
    have step2 : (op (op (op (op (op p p) (op p p)) p) p) p) = (op (op p p) p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step4 : (op (op p p) q) = (op (op (op (op p p) p) p) q) := congr (congrArg op (Eq.symm step3)) rfl
    have step5 : p = (op (op (op (op p p) p) p) q) := h q p p p
    have step6 : (op (op (op p p) q) p) = (op p p) := congr (congrArg op (Eq.trans step4 (Eq.symm step5))) rfl
    have step7 : (op (op (op (op p p) q) p) p) = (op (op p p) p) := congr (congrArg op step6) rfl
    have step8 : q = (op (op (op (op p p) q) p) p) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c3148_7_prove

theorem c7_765_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L765 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_765_prove

theorem c3148_765_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L765 A op) := fun A op h => c7_765_prove A op (c3148_7_prove A op h)
#print axioms c3148_765_prove

theorem c7_206_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L206 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_206_prove

theorem c3148_206_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L206 A op) := fun A op h => c7_206_prove A op (c3148_7_prove A op h)
#print axioms c3148_206_prove

theorem c7_2310_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2310 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2310_prove

theorem c3148_2310_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L2310 A op) := fun A op h => c7_2310_prove A op (c3148_7_prove A op h)
#print axioms c3148_2310_prove

theorem c7_3397_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3397 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3397_prove

theorem c3148_3397_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L3397 A op) := fun A op h => c7_3397_prove A op (c3148_7_prove A op h)
#print axioms c3148_3397_prove

theorem c7_907_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L907 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_907_prove

theorem c3148_907_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L907 A op) := fun A op h => c7_907_prove A op (c3148_7_prove A op h)
#print axioms c3148_907_prove

theorem c7_582_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L582 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_582_prove

theorem c3148_582_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L582 A op) := fun A op h => c7_582_prove A op (c3148_7_prove A op h)
#print axioms c3148_582_prove

theorem c7_1737_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1737 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1737_prove

theorem c3148_1737_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L1737 A op) := fun A op h => c7_1737_prove A op (c3148_7_prove A op h)
#print axioms c3148_1737_prove

theorem c7_3867_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3867 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3867_prove

theorem c3148_3867_prove : (∀ (A : Type) (op : A → A → A), L3148 A op → L3867 A op) := fun A op h => c7_3867_prove A op (c3148_7_prove A op h)
#print axioms c3148_3867_prove
