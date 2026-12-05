import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L539 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op x z))))
def L896 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x z) (op y w)))
def L960 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op x x)))
def L1052 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op y z)) y))
def L1264 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) y) z))
def L1669 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op z y) y))
def L1908 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) (op y x))
def L3110 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) x) z) z)
def L3713 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x x) (op x z))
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

theorem c3110_4_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L4 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op (op p p) p) p) p) p) := h p (op p p) p
    have step1 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step2 : (op (op (op (op (op p p) p) p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op (op p (op p p)) (op p p)) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op (op p p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step6 : (op (op (op p (op p p)) (op p p)) q) = (op (op (op p p) p) q) := congr (congrArg op (Eq.trans step4 (Eq.symm step5))) rfl
    have step7 : (op p q) = (op (op (op p p) p) q) := congr (congrArg op (Eq.trans (Eq.trans step0 step2) (Eq.symm step5))) rfl
    have step8 : (op (op (op (op p (op p p)) (op p p)) q) q) = (op (op p q) q) := congr (congrArg op (Eq.trans step6 (Eq.symm step7))) rfl
    have step9 : (op p p) = (op (op (op (op p (op p p)) (op p p)) q) q) := h (op p p) p q
    have step10 : (op (op (op p q) q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.symm step8) (Eq.symm step9)) (Eq.symm step2)) (Eq.symm step0))) rfl
    have step11 : (op (op (op (op p q) q) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step10 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step12 : q = (op (op (op (op p q) q) p) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step11)) (Eq.symm step12))
  exact collapse _ _
#print axioms c3110_4_prove

theorem c4_1669_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1669 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op (op z y) y)))) (Eq.symm (h x y)))))
#print axioms c4_1669_prove

theorem c3110_1669_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L1669 A op) := fun A op h => c4_1669_prove A op (c3110_4_prove A op h)
#print axioms c3110_1669_prove

theorem c4_1052_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1052 A op) := by
  intro A op h x y z
  exact (h x (op (op y (op y z)) y))
#print axioms c4_1052_prove

theorem c3110_1052_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L1052 A op) := fun A op h => c4_1052_prove A op (c3110_4_prove A op h)
#print axioms c3110_1052_prove

theorem c4_1264_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1264 A op) := by
  intro A op h x y z
  exact (h x (op (op (op y z) y) z))
#print axioms c4_1264_prove

theorem c3110_1264_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L1264 A op) := fun A op h => c4_1264_prove A op (c3110_4_prove A op h)
#print axioms c3110_1264_prove

theorem c4_3713_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3713 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) (op x z)))) (Eq.symm (h x x)))))
#print axioms c4_3713_prove

theorem c3110_3713_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L3713 A op) := fun A op h => c4_3713_prove A op (c3110_4_prove A op h)
#print axioms c3110_3713_prove

theorem c3110_15_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L15 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op (op p p) p) p) p) p) := h p (op p p) p
    have step1 : p = (op (op (op (op p p) p) p) p) := h p p p
    have step2 : (op (op (op (op (op p p) p) p) p) p) = (op p p) := congr (congrArg op (Eq.symm step1)) rfl
    have step3 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op (op p (op p p)) (op p p)) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op (op p p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) rfl
    have step6 : (op (op (op p (op p p)) (op p p)) q) = (op (op (op p p) p) q) := congr (congrArg op (Eq.trans step4 (Eq.symm step5))) rfl
    have step7 : (op p q) = (op (op (op p p) p) q) := congr (congrArg op (Eq.trans (Eq.trans step0 step2) (Eq.symm step5))) rfl
    have step8 : (op (op (op (op p (op p p)) (op p p)) q) q) = (op (op p q) q) := congr (congrArg op (Eq.trans step6 (Eq.symm step7))) rfl
    have step9 : (op p p) = (op (op (op (op p (op p p)) (op p p)) q) q) := h (op p p) p q
    have step10 : (op (op (op p q) q) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.symm step8) (Eq.symm step9)) (Eq.symm step2)) (Eq.symm step0))) rfl
    have step11 : (op (op (op (op p q) q) p) p) = (op p p) := congr (congrArg op (Eq.trans (Eq.trans step10 (Eq.symm step2)) (Eq.symm step0))) rfl
    have step12 : q = (op (op (op (op p q) q) p) p) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step11)) (Eq.symm step12))
  exact collapse _ _
#print axioms c3110_15_prove

theorem c15_896_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L896 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p (op p p)
    have step1 : p = (op p (op p p)) := h p p p
    have step2 : (op p (op p (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.symm step1)
    have step4 : p = (op q (op p (op p p))) := h p q (op p p)
    have step5 : (op p (op q p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step6 : q = (op p (op q p)) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c15_896_prove

theorem c3110_896_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L896 A op) := fun A op h => c15_896_prove A op (c3110_15_prove A op h)
#print axioms c3110_896_prove

theorem c15_960_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L960 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p (op p p)
    have step1 : p = (op p (op p p)) := h p p p
    have step2 : (op p (op p (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.symm step1)
    have step4 : p = (op q (op p (op p p))) := h p q (op p p)
    have step5 : (op p (op q p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step6 : q = (op p (op q p)) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c15_960_prove

theorem c3110_960_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L960 A op) := fun A op h => c15_960_prove A op (c3110_15_prove A op h)
#print axioms c3110_960_prove

theorem c15_539_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L539 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p (op p p)
    have step1 : p = (op p (op p p)) := h p p p
    have step2 : (op p (op p (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.symm step1)
    have step4 : p = (op q (op p (op p p))) := h p q (op p p)
    have step5 : (op p (op q p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step6 : q = (op p (op q p)) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c15_539_prove

theorem c3110_539_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L539 A op) := fun A op h => c15_539_prove A op (c3110_15_prove A op h)
#print axioms c3110_539_prove

theorem c15_1908_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L1908 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p p))) := h p p (op p p)
    have step1 : p = (op p (op p p)) := h p p p
    have step2 : (op p (op p (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.symm step1)
    have step4 : p = (op q (op p (op p p))) := h p q (op p p)
    have step5 : (op p (op q p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
    have step6 : q = (op p (op q p)) := h q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step5)) (Eq.symm step6))
  exact collapse _ _
#print axioms c15_1908_prove

theorem c3110_1908_prove : (∀ (A : Type) (op : A → A → A), L3110 A op → L1908 A op) := fun A op h => c15_1908_prove A op (c3110_15_prove A op h)
#print axioms c3110_1908_prove
