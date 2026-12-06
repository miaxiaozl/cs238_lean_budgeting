import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L137 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z x) w))
def L438 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op y (op x z))))
def L485 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op x z))))
def L1761 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op x y) z))
def L1913 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) (op z y))
def L3478 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op x z) y))
def L3621 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z y) y))
def L3957 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op x z)) x)
def L4476 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op x z) y)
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

theorem c485_15_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L15 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op (op v2 (op v3 (op v2 v3))) v2))) = v1 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 (op (op v2 (op v3 (op v2 v3))) hole)))) (Eq.symm (h v2 v1 v3)))) (Eq.symm (h v1 v0 (op v2 (op v3 (op v2 v3))))))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 hole))) (Eq.symm (h v2 (op (op v2 (op v0 (op v2 v0))) (op v0 (op (op v2 (op v0 (op v2 v0))) v0))) v0)))) (derived2 v0 v1 (op v2 (op v0 (op v2 v0))) v0))
  exact (Eq.symm (derived3 y x z))
#print axioms c485_15_prove

theorem c15_3621_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3621 A op) := by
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
#print axioms c15_3621_prove

theorem c485_3621_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L3621 A op) := fun A op h => c15_3621_prove A op (c485_15_prove A op h)
#print axioms c485_3621_prove

theorem c15_1913_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L1913 A op) := by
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
#print axioms c15_1913_prove

theorem c485_1913_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L1913 A op) := fun A op h => c15_1913_prove A op (c485_15_prove A op h)
#print axioms c485_1913_prove

theorem c15_3478_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3478 A op) := by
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
#print axioms c15_3478_prove

theorem c485_3478_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L3478 A op) := fun A op h => c15_3478_prove A op (c485_15_prove A op h)
#print axioms c485_3478_prove

theorem c15_137_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L137 A op) := by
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
#print axioms c15_137_prove

theorem c485_137_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L137 A op) := fun A op h => c15_137_prove A op (c485_15_prove A op h)
#print axioms c485_137_prove

theorem c15_3957_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3957 A op) := by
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
#print axioms c15_3957_prove

theorem c485_3957_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L3957 A op) := fun A op h => c15_3957_prove A op (c485_15_prove A op h)
#print axioms c485_3957_prove

theorem c15_4476_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L4476 A op) := by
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
#print axioms c15_4476_prove

theorem c485_4476_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L4476 A op) := fun A op h => c15_4476_prove A op (c485_15_prove A op h)
#print axioms c485_4476_prove

theorem c15_438_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L438 A op) := by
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
#print axioms c15_438_prove

theorem c485_438_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L438 A op) := fun A op h => c15_438_prove A op (c485_15_prove A op h)
#print axioms c485_438_prove

theorem c15_1761_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L1761 A op) := by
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
#print axioms c15_1761_prove

theorem c485_1761_prove : (∀ (A : Type) (op : A → A → A), L485 A op → L1761 A op) := fun A op h => c15_1761_prove A op (c485_15_prove A op h)
#print axioms c485_1761_prove
