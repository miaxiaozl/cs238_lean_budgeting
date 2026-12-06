import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L87 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y y)))
def L451 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z (op y y))))
def L594 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op y y))))
def L735 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op z w) x)))
def L1576 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op y (op y w)))
def L2700 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) (op x y)) y)
def L3229 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) x) z)
def L3328 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op z (op x w)))
def L3666 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x y) (op x z))
def L4584 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) x) = (op (op x y) x)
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

theorem c3229_87_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L87 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op (op p p) p) p) p) p) := h p p (op p p) p
    have step1 : p = (op (op (op (op p p) p) p) p) := h p p p p
    have step2 : (op (op (op (op (op p p) p) p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op (op p p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step4 : (op (op (op p p) p) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step5 : (op (op (op (op p p) p) q) p) = (op (op p q) p) := congr (congrArg op step4) rfl
    have step6 : q = (op (op (op (op p p) p) q) p) := h p q p p
    have step7 : (op (op (op p q) p) q) = (op q q) := congr (congrArg op (Eq.trans (Eq.symm step5) (Eq.symm step6))) rfl
    have step8 : (op (op (op (op p q) p) q) q) = (op (op q q) q) := congr (congrArg op step7) rfl
    have step9 : q = (op (op (op (op p q) p) q) q) := h p q p q
    have step10 : (op (op (op q q) q) p) = (op (op (op p q) p) p) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.symm step8) (Eq.symm step9)) step6) step5)) rfl
    have step11 : (op (op p p) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step12 : (op (op (op p p) q) p) = (op (op p q) p) := congr (congrArg op step11) rfl
    have step13 : (op (op (op (op p p) q) p) p) = (op (op (op p q) p) p) := congr (congrArg op step12) rfl
    have step14 : p = (op (op (op (op p p) q) p) p) := h q p p p
    have step15 : (op (op (op (op q q) q) p) q) = (op p q) := congr (congrArg op (Eq.trans (Eq.trans step10 (Eq.symm step13)) (Eq.symm step14))) rfl
    have step16 : p = (op (op (op (op q q) q) p) q) := h q p q q
    have step17 : (op (op (op (op p p) p) q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step4 (Eq.symm step15)) (Eq.symm step16))) rfl
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step17)) (Eq.symm step6))
  exact collapse _ _
#print axioms c3229_87_prove

theorem c87_1576_prove : (∀ (A : Type) (op : A → A → A), L87 A op → L1576 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c87_1576_prove

theorem c3229_1576_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L1576 A op) := fun A op h => c87_1576_prove A op (c3229_87_prove A op h)
#print axioms c3229_1576_prove

theorem c87_2700_prove : (∀ (A : Type) (op : A → A → A), L87 A op → L2700 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c87_2700_prove

theorem c3229_2700_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L2700 A op) := fun A op h => c87_2700_prove A op (c3229_87_prove A op h)
#print axioms c3229_2700_prove

theorem c87_594_prove : (∀ (A : Type) (op : A → A → A), L87 A op → L594 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c87_594_prove

theorem c3229_594_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L594 A op) := fun A op h => c87_594_prove A op (c3229_87_prove A op h)
#print axioms c3229_594_prove

theorem c87_3328_prove : (∀ (A : Type) (op : A → A → A), L87 A op → L3328 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c87_3328_prove

theorem c3229_3328_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L3328 A op) := fun A op h => c87_3328_prove A op (c3229_87_prove A op h)
#print axioms c3229_3328_prove

theorem c87_451_prove : (∀ (A : Type) (op : A → A → A), L87 A op → L451 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c87_451_prove

theorem c3229_451_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L451 A op) := fun A op h => c87_451_prove A op (c3229_87_prove A op h)
#print axioms c3229_451_prove

theorem c87_4584_prove : (∀ (A : Type) (op : A → A → A), L87 A op → L4584 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c87_4584_prove

theorem c3229_4584_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L4584 A op) := fun A op h => c87_4584_prove A op (c3229_87_prove A op h)
#print axioms c3229_4584_prove

theorem c87_3666_prove : (∀ (A : Type) (op : A → A → A), L87 A op → L3666 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c87_3666_prove

theorem c3229_3666_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L3666 A op) := fun A op h => c87_3666_prove A op (c3229_87_prove A op h)
#print axioms c3229_3666_prove

theorem c87_735_prove : (∀ (A : Type) (op : A → A → A), L87 A op → L735 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p p
    have step1 : q = (op p (op p (op p p))) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c87_735_prove

theorem c3229_735_prove : (∀ (A : Type) (op : A → A → A), L3229 A op → L735 A op) := fun A op h => c87_735_prove A op (c3229_87_prove A op h)
#print axioms c3229_735_prove
