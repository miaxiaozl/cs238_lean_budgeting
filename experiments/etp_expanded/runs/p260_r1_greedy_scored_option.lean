import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L687 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op z x) y)))
def L1290 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x y) y) z))
def L1790 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z x) y))
def L2339 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op y x))) z)
def L2549 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y y) z)) w)
def L2730 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op z w)) z)
def L3213 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) z) x) w)
def L3873 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x (op y z)) x)
def L4284 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op x (op y y))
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

theorem c2_3213_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3213 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3213_prove

theorem c2_1790_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1790 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1790_prove

theorem c2_2549_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2549 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2549_prove

theorem c30_2339_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2339 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_2339_prove

theorem c7_3213_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3213 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3213_prove

theorem c30_1290_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L1290 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_1290_prove

theorem c30_2730_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2730 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_2730_prove

theorem c7_1790_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1790 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1790_prove

theorem c2_2730_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2730 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2730_prove

theorem c7_2730_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2730 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2730_prove

theorem c30_4284_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L4284 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_4284_prove

theorem c30_1790_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L1790 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_1790_prove

theorem c7_1290_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1290 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1290_prove

theorem c7_3873_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3873 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3873_prove

theorem c7_2549_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2549 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2549_prove

theorem c7_2339_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2339 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2339_prove

theorem c7_4284_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4284 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4284_prove

theorem c2_2339_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2339 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2339_prove

theorem c30_3213_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3213 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_3213_prove

theorem c2_4284_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4284 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4284_prove

theorem c30_3873_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3873 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_3873_prove

theorem c2_3873_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3873 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3873_prove

theorem c2_1290_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1290 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1290_prove

theorem c30_2549_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2549 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op p p) p) p) := h p (op p p) p
    have step1 : p = (op (op p p) p) := h p p p
    have step2 : (op (op (op p p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.symm step1)) rfl
    have step4 : p = (op (op (op p p) p) q) := h p (op p p) q
    have step5 : (op (op p q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) rfl
    have step6 : q = (op (op p q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c30_2549_prove
