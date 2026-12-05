import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L1031 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x (op y z)) x))
def L2708 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op y x)) z)
def L2794 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op y y)) w)
def L2816 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op z w)) x)
def L2901 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x x)) x) z)
def L3177 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) x) x) y)
def L3644 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w z) y))
def L3735 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op y x))
def L3827 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) (op z x))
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

theorem c3177_30_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L30 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step1 : (op p (op p p)) = (op (op (op (op (op p p) p) p) p) (op p p)) := congr (congrArg op step0) rfl
    have step2 : p = (op (op (op (op (op p p) p) p) p) (op p p)) := h p (op p p) p
    have step3 : (op (op p (op p p)) p) = (op p p) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
    have step4 : (op (op (op p (op p p)) p) p) = (op (op p p) p) := congr (congrArg op step3) rfl
    have step5 : (op (op (op (op p (op p p)) p) p) p) = (op (op (op p p) p) p) := congr (congrArg op step4) rfl
    have step6 : p = (op (op (op (op p (op p p)) p) p) p) := h p p (op p p)
    have step7 : (op (op (op (op p p) p) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step5) (Eq.symm step6))) rfl
    have step8 : (op (op p p) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step7) (Eq.symm step0))) rfl
    have step9 : (op p q) = (op (op (op (op p p) (op p q)) (op p q)) p) := h (op p q) p p
    have step10 : p = (op (op (op (op p q) p) p) p) := h p p q
    have step11 : (op (op (op (op (op p q) p) p) p) (op p q)) = (op (op p p) (op p q)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.symm step10) step0) step7)) rfl
    have step12 : p = (op (op (op (op (op p q) p) p) p) (op p q)) := h p (op p q) p
    have step13 : (op (op (op p p) (op p q)) (op p q)) = (op (op p p) (op p q)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.symm step11) (Eq.symm step12)) step0) step7)) rfl
    have step14 : (op (op (op (op p p) (op p q)) (op p q)) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step13 (Eq.symm step11)) (Eq.symm step12))) rfl
    have step15 : (op (op (op p p) q) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step8 step9) step14) (Eq.symm step7)) (Eq.symm step0))) rfl
    have step16 : (op (op (op (op p p) q) q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step15 step9) step14) (Eq.symm step7)) (Eq.symm step0))) rfl
    have step17 : q = (op (op (op (op p p) q) q) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step7) (Eq.symm step16)) (Eq.symm step17))
  exact collapse _ _
#print axioms c3177_30_prove

theorem c30_2794_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2794 A op) := by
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
#print axioms c30_2794_prove

theorem c3177_2794_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L2794 A op) := fun A op h => c30_2794_prove A op (c3177_30_prove A op h)
#print axioms c3177_2794_prove

theorem c30_3644_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3644 A op) := by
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
#print axioms c30_3644_prove

theorem c3177_3644_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L3644 A op) := fun A op h => c30_3644_prove A op (c3177_30_prove A op h)
#print axioms c3177_3644_prove

theorem c30_1031_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L1031 A op) := by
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
#print axioms c30_1031_prove

theorem c3177_1031_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L1031 A op) := fun A op h => c30_1031_prove A op (c3177_30_prove A op h)
#print axioms c3177_1031_prove

theorem c30_2708_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2708 A op) := by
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
#print axioms c30_2708_prove

theorem c3177_2708_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L2708 A op) := fun A op h => c30_2708_prove A op (c3177_30_prove A op h)
#print axioms c3177_2708_prove

theorem c30_3827_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3827 A op) := by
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
#print axioms c30_3827_prove

theorem c3177_3827_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L3827 A op) := fun A op h => c30_3827_prove A op (c3177_30_prove A op h)
#print axioms c3177_3827_prove

theorem c30_3735_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L3735 A op) := by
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
#print axioms c30_3735_prove

theorem c3177_3735_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L3735 A op) := fun A op h => c30_3735_prove A op (c3177_30_prove A op h)
#print axioms c3177_3735_prove

theorem c30_2816_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2816 A op) := by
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
#print axioms c30_2816_prove

theorem c3177_2816_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L2816 A op) := fun A op h => c30_2816_prove A op (c3177_30_prove A op h)
#print axioms c3177_2816_prove

theorem c30_2901_prove : (∀ (A : Type) (op : A → A → A), L30 A op → L2901 A op) := by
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
#print axioms c30_2901_prove

theorem c3177_2901_prove : (∀ (A : Type) (op : A → A → A), L3177 A op → L2901 A op) := fun A op h => c30_2901_prove A op (c3177_30_prove A op h)
#print axioms c3177_2901_prove
