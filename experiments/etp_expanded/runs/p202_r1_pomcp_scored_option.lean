import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L136 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) z))
def L487 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op y x))))
def L696 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op z z) z)))
def L1916 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x z)) (op w x))
def L2098 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) y) (op x y))
def L2652 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) (op y y)) x)
def L2839 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w w)) w)
def L3958 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op x z)) y)
def L4251 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) y) u)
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

theorem c2_3958_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3958 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3958_prove

theorem c2_136_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L136 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_136_prove

theorem c2_2839_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2839 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2839_prove

theorem c15_3958_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3958 A op) := by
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
#print axioms c15_3958_prove

theorem c5_2652_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2652 A op) := by
  intro A op h x y
  exact (h x (op (op x x) (op y y)))
#print axioms c5_2652_prove

theorem c5_1916_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1916 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op w x) (op y (op x z))))) (Eq.symm (h x w)))))
#print axioms c5_1916_prove

theorem c15_136_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L136 A op) := by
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
#print axioms c15_136_prove

theorem c2_1916_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1916 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1916_prove

theorem c15_1916_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L1916 A op) := by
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
#print axioms c15_1916_prove

theorem c15_2652_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L2652 A op) := by
  intro A op h x y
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
#print axioms c15_2652_prove

theorem c15_487_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L487 A op) := by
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
#print axioms c15_487_prove

theorem c15_2839_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L2839 A op) := by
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
#print axioms c15_2839_prove

theorem c15_696_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L696 A op) := by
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
#print axioms c15_696_prove

theorem c15_4251_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L4251 A op) := by
  intro A op h u w x y z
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
#print axioms c15_4251_prove

theorem c2_696_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L696 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_696_prove

theorem c5_3958_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3958 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op y (op x z)))))))
#print axioms c5_3958_prove

theorem c2_4251_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4251 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4251_prove

theorem c5_487_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L487 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op x (op z (op y x))) y))) (congrArg (fun hole => (op x hole)) (Eq.symm (h (op y x) z)))) (congrArg (fun hole => (op x hole)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c5_487_prove

theorem c2_487_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L487 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_487_prove

theorem c2_2652_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2652 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2652_prove
