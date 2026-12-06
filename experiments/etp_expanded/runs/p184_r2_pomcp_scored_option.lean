import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L1051 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op y z)) x))
def L1431 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y (op x x)))
def L2062 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) y) (op x z))
def L2562 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y z) w)) x)
def L2646 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) (op x y)) x)
def L3152 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) y) y) x)
def L3153 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) y) y) y)
def L3446 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op w y)))
def L4660 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op y z) x)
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

theorem c3153_1051_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L1051 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3153_1051_prove

theorem c15_2562_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L2562 A op) := by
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
#print axioms c15_2562_prove

theorem c5_1431_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1431 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op y (op x x)) (op x x)))) (Eq.symm (h (op x x) y))) (Eq.symm (h x x)))))
#print axioms c5_1431_prove

theorem c3153_5_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L5 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3153_5_prove

theorem c3153_1431_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L1431 A op) := fun A op h => c5_1431_prove A op (c3153_5_prove A op h)
#print axioms c3153_1431_prove

theorem c5_3446_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3446 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op w (op w y)) z))) (Eq.symm (h (op w y) w))) (Eq.symm (h y w)))))
#print axioms c5_3446_prove

theorem c3153_3446_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L3446 A op) := fun A op h => c5_3446_prove A op (c3153_5_prove A op h)
#print axioms c3153_3446_prove

theorem c5_3152_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3152 A op) := by
  intro A op h x y
  exact (h x (op (op (op y y) y) y))
#print axioms c5_3152_prove

theorem c3153_3152_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L3152 A op) := fun A op h => c5_3152_prove A op (c3153_5_prove A op h)
#print axioms c3153_3152_prove

theorem c5_2562_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2562 A op) := by
  intro A op h w x y z
  exact (h x (op y (op (op y z) w)))
#print axioms c5_2562_prove

theorem c3153_2562_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L2562 A op) := fun A op h => c5_2562_prove A op (c3153_5_prove A op h)
#print axioms c3153_2562_prove

theorem c5_2646_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2646 A op) := by
  intro A op h x y
  exact (h x (op (op x x) (op x y)))
#print axioms c5_2646_prove

theorem c3153_2646_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L2646 A op) := fun A op h => c5_2646_prove A op (c3153_5_prove A op h)
#print axioms c3153_2646_prove

theorem c3153_15_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L15 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op (op (op p p) p) p) p) := h p p
    have step1 : q = (op (op (op (op p p) p) p) p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c3153_15_prove

theorem c15_4660_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L4660 A op) := by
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
#print axioms c15_4660_prove

theorem c3153_4660_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L4660 A op) := fun A op h => c15_4660_prove A op (c3153_15_prove A op h)
#print axioms c3153_4660_prove

theorem c15_2062_prove : (∀ (A : Type) (op : A → A → A), L15 A op → L2062 A op) := by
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
#print axioms c15_2062_prove

theorem c3153_2062_prove : (∀ (A : Type) (op : A → A → A), L3153 A op → L2062 A op) := fun A op h => c15_2062_prove A op (c3153_15_prove A op h)
#print axioms c3153_2062_prove
