import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L83 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x y)))
def L823 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x y) (op x y)))
def L970 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op z z)))
def L1721 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op (op x y) x))
def L3103 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y x) x) x) y)
def L3563 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op y z) z))
def L3655 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op w u) z))
def L4088 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y x) z) z)
def L4305 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op z (op y z))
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

theorem c83_823_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L823 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p q) (op p p))) := h p p (op p q)
    have step1 : (op p p) = (op p (op p (op (op p p) p))) := h (op p p) p p
    have step2 : p = (op p (op p (op p p))) := h p p p
    have step3 : (op (op p p) (op p (op p (op p p)))) = (op (op p p) p) := congr (congrArg op rfl) (Eq.symm step2)
    have step4 : p = (op (op p p) (op p (op p (op p p)))) := h p (op p p) p
    have step5 : (op p (op (op p p) p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step6 : (op p (op p (op (op p p) p))) = (op p (op p p)) := congr (congrArg op rfl) step5
    have step7 : (op q (op (op p p) p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step8 : (op p (op q (op (op p p) p))) = (op p (op q p)) := congr (congrArg op rfl) step7
    have step9 : (op p p) = (op p (op q (op (op p p) p))) := h (op p p) p q
    have step10 : (op p (op p (op q p))) = (op p (op p p)) := congr (congrArg op rfl) (Eq.trans (Eq.symm step8) (Eq.symm step9))
    have step11 : q = (op p (op p (op q p))) := h q p p
    have step12 : (op (op p p) (op p (op p (op p p)))) = (op q p) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step1 step6) (Eq.symm step10)) (Eq.symm step11))) (Eq.symm step2)
    have step13 : (op (op q p) (op p (op p (op q p)))) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step12) (Eq.symm step4))) (Eq.symm step11)
    have step14 : p = (op (op q p) (op p (op p (op q p)))) := h p (op q p) p
    have step15 : (op (op p q) (op p p)) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step13) (Eq.symm step14))) (Eq.trans (Eq.trans (Eq.trans step1 step6) (Eq.symm step10)) (Eq.symm step11))
    have step16 : (op p (op (op p q) (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step15 (Eq.symm step13)) (Eq.symm step14))
    exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step16) step1) step6) (Eq.symm step10)) (Eq.symm step11))
  exact collapse _ _
#print axioms c83_823_prove

theorem c83_1721_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L1721 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p q) (op p p))) := h p p (op p q)
    have step1 : (op p p) = (op p (op p (op (op p p) p))) := h (op p p) p p
    have step2 : p = (op p (op p (op p p))) := h p p p
    have step3 : (op (op p p) (op p (op p (op p p)))) = (op (op p p) p) := congr (congrArg op rfl) (Eq.symm step2)
    have step4 : p = (op (op p p) (op p (op p (op p p)))) := h p (op p p) p
    have step5 : (op p (op (op p p) p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step6 : (op p (op p (op (op p p) p))) = (op p (op p p)) := congr (congrArg op rfl) step5
    have step7 : (op q (op (op p p) p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step8 : (op p (op q (op (op p p) p))) = (op p (op q p)) := congr (congrArg op rfl) step7
    have step9 : (op p p) = (op p (op q (op (op p p) p))) := h (op p p) p q
    have step10 : (op p (op p (op q p))) = (op p (op p p)) := congr (congrArg op rfl) (Eq.trans (Eq.symm step8) (Eq.symm step9))
    have step11 : q = (op p (op p (op q p))) := h q p p
    have step12 : (op (op p p) (op p (op p (op p p)))) = (op q p) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step1 step6) (Eq.symm step10)) (Eq.symm step11))) (Eq.symm step2)
    have step13 : (op (op q p) (op p (op p (op q p)))) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step12) (Eq.symm step4))) (Eq.symm step11)
    have step14 : p = (op (op q p) (op p (op p (op q p)))) := h p (op q p) p
    have step15 : (op (op p q) (op p p)) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step13) (Eq.symm step14))) (Eq.trans (Eq.trans (Eq.trans step1 step6) (Eq.symm step10)) (Eq.symm step11))
    have step16 : (op p (op (op p q) (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step15 (Eq.symm step13)) (Eq.symm step14))
    exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step16) step1) step6) (Eq.symm step10)) (Eq.symm step11))
  exact collapse _ _
#print axioms c83_1721_prove

theorem c83_2_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op (op p q) (op p p))) := h p p (op p q)
    have step1 : (op p p) = (op p (op p (op (op p p) p))) := h (op p p) p p
    have step2 : p = (op p (op p (op p p))) := h p p p
    have step3 : (op (op p p) (op p (op p (op p p)))) = (op (op p p) p) := congr (congrArg op rfl) (Eq.symm step2)
    have step4 : p = (op (op p p) (op p (op p (op p p)))) := h p (op p p) p
    have step5 : (op p (op (op p p) p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step6 : (op p (op p (op (op p p) p))) = (op p (op p p)) := congr (congrArg op rfl) step5
    have step7 : (op q (op (op p p) p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step8 : (op p (op q (op (op p p) p))) = (op p (op q p)) := congr (congrArg op rfl) step7
    have step9 : (op p p) = (op p (op q (op (op p p) p))) := h (op p p) p q
    have step10 : (op p (op p (op q p))) = (op p (op p p)) := congr (congrArg op rfl) (Eq.trans (Eq.symm step8) (Eq.symm step9))
    have step11 : q = (op p (op p (op q p))) := h q p p
    have step12 : (op (op p p) (op p (op p (op p p)))) = (op q p) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step1 step6) (Eq.symm step10)) (Eq.symm step11))) (Eq.symm step2)
    have step13 : (op (op q p) (op p (op p (op q p)))) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step12) (Eq.symm step4))) (Eq.symm step11)
    have step14 : p = (op (op q p) (op p (op p (op q p)))) := h p (op q p) p
    have step15 : (op (op p q) (op p p)) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step13) (Eq.symm step14))) (Eq.trans (Eq.trans (Eq.trans step1 step6) (Eq.symm step10)) (Eq.symm step11))
    have step16 : (op p (op (op p q) (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step15 (Eq.symm step13)) (Eq.symm step14))
    exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step16) step1) step6) (Eq.symm step10)) (Eq.symm step11))
  exact collapse _ _
#print axioms c83_2_prove

theorem c2_3103_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3103 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3103_prove

theorem c83_3103_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L3103 A op) := fun A op h => c2_3103_prove A op (c83_2_prove A op h)
#print axioms c83_3103_prove

theorem c2_4305_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4305 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4305_prove

theorem c83_4305_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L4305 A op) := fun A op h => c2_4305_prove A op (c83_2_prove A op h)
#print axioms c83_4305_prove

theorem c2_3563_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3563 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3563_prove

theorem c83_3563_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L3563 A op) := fun A op h => c2_3563_prove A op (c83_2_prove A op h)
#print axioms c83_3563_prove

theorem c2_970_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L970 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_970_prove

theorem c83_970_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L970 A op) := fun A op h => c2_970_prove A op (c83_2_prove A op h)
#print axioms c83_970_prove

theorem c2_4088_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4088 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4088_prove

theorem c83_4088_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L4088 A op) := fun A op h => c2_4088_prove A op (c83_2_prove A op h)
#print axioms c83_4088_prove

theorem c2_3655_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3655 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3655_prove

theorem c83_3655_prove : (∀ (A : Type) (op : A → A → A), L83 A op → L3655 A op) := fun A op h => c2_3655_prove A op (c83_2_prove A op h)
#print axioms c83_3655_prove
