import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L681 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op y y) z)))
def L702 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op x (op (op z w) u)))
def L727 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z y) x)))
def L772 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op y w) w)))
def L2906 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x x)) z) y)
def L2927 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x z)) z) x)
def L3078 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x y) y) y) x)
def L3250 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) u) w)
def L3362 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op x x)))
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

theorem c2906_15_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L15 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op v0 v0))) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 (op v0 v0)))) (Eq.symm (h v0 v1 (op v2 v2))))) (Eq.symm (h v2 (op v1 (op v0 v0)) v1)))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v0 v0) v0)))) (derived1 v0 (op (op (op v0 v0) (op v1 v1)) v0) v2))
  exact (Eq.symm (derived3 y (op x z) x))
#print axioms c2906_15_prove

theorem c15_681_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L681 A op) := by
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
#print axioms c15_681_prove

theorem c2906_681_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L681 A op) := fun A op h => c15_681_prove A op (c2906_15_prove A op h)
#print axioms c2906_681_prove

theorem c15_2927_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L2927 A op) := by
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
#print axioms c15_2927_prove

theorem c2906_2927_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L2927 A op) := fun A op h => c15_2927_prove A op (c2906_15_prove A op h)
#print axioms c2906_2927_prove

theorem c15_3250_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3250 A op) := by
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
#print axioms c15_3250_prove

theorem c2906_3250_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L3250 A op) := fun A op h => c15_3250_prove A op (c2906_15_prove A op h)
#print axioms c2906_3250_prove

theorem c15_702_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L702 A op) := by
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
#print axioms c15_702_prove

theorem c2906_702_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L702 A op) := fun A op h => c15_702_prove A op (c2906_15_prove A op h)
#print axioms c2906_702_prove

theorem c15_3078_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3078 A op) := by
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
#print axioms c15_3078_prove

theorem c2906_3078_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L3078 A op) := fun A op h => c15_3078_prove A op (c2906_15_prove A op h)
#print axioms c2906_3078_prove

theorem c15_772_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L772 A op) := by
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
#print axioms c15_772_prove

theorem c2906_772_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L772 A op) := fun A op h => c15_772_prove A op (c2906_15_prove A op h)
#print axioms c2906_772_prove

theorem c15_3362_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L3362 A op) := by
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
#print axioms c15_3362_prove

theorem c2906_3362_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L3362 A op) := fun A op h => c15_3362_prove A op (c2906_15_prove A op h)
#print axioms c2906_3362_prove

theorem c15_727_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L727 A op) := by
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
#print axioms c15_727_prove

theorem c2906_727_prove : (∀ (A : Type) (op : A → A → A), L2906 A op → L727 A op) := fun A op h => c15_727_prove A op (c2906_15_prove A op h)
#print axioms c2906_727_prove
