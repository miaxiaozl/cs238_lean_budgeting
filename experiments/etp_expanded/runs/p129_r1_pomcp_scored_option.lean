import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L903 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x z) (op w z)))
def L1084 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op y x)) z))
def L1124 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op y y)) z))
def L1388 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z z) y) y))
def L1710 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op z z) y))
def L2717 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op z x)) y)
def L3050 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op (op (op x x) x) x) x)
def L3539 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op z z) w))
def L3987 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op y (op z w)) u)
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

theorem c1084_15_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L15 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v2 (op v0 v2)) v0)))) (Eq.symm (h v2 v0 (op (op v1 (op (op v2 (op v0 v2)) v1)) v0))))
  exact (Eq.symm (derived1 y (op x z) x))
#print axioms c1084_15_prove

theorem c15_1388_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L1388 A op) := by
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
#print axioms c15_1388_prove

theorem c1084_1388_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L1388 A op) := fun A op h => c15_1388_prove A op (c1084_15_prove A op h)
#print axioms c1084_1388_prove

theorem c15_2717_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L2717 A op) := by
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
#print axioms c15_2717_prove

theorem c1084_2717_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L2717 A op) := fun A op h => c15_2717_prove A op (c1084_15_prove A op h)
#print axioms c1084_2717_prove

theorem c15_3539_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3539 A op) := by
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
#print axioms c15_3539_prove

theorem c1084_3539_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L3539 A op) := fun A op h => c15_3539_prove A op (c1084_15_prove A op h)
#print axioms c1084_3539_prove

theorem c15_903_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L903 A op) := by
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
#print axioms c15_903_prove

theorem c1084_903_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L903 A op) := fun A op h => c15_903_prove A op (c1084_15_prove A op h)
#print axioms c1084_903_prove

theorem c15_1710_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L1710 A op) := by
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
#print axioms c15_1710_prove

theorem c1084_1710_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L1710 A op) := fun A op h => c15_1710_prove A op (c1084_15_prove A op h)
#print axioms c1084_1710_prove

theorem c15_1124_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L1124 A op) := by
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
#print axioms c15_1124_prove

theorem c1084_1124_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L1124 A op) := fun A op h => c15_1124_prove A op (c1084_15_prove A op h)
#print axioms c1084_1124_prove

theorem c15_3987_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3987 A op) := by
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
#print axioms c15_3987_prove

theorem c1084_3987_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L3987 A op) := fun A op h => c15_3987_prove A op (c1084_15_prove A op h)
#print axioms c1084_3987_prove

theorem c15_3050_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3050 A op) := by
  intro A op h x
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
#print axioms c15_3050_prove

theorem c1084_3050_prove : (∀ (A : Type) (op : A → A → A), L1084 A op → L3050 A op) := fun A op h => c15_3050_prove A op (c1084_15_prove A op h)
#print axioms c1084_3050_prove
