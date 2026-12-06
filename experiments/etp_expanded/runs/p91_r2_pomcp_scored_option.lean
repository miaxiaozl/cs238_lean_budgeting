import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L71 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z w)))
def L630 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op (op x x) y)))
def L827 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) (op y z)))
def L878 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x x) (op z w)))
def L1774 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y x) z))
def L3010 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z z)) x) w)
def L3351 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op x (op z w)))
def L3367 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op y y)))
def L4235 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) z) z)
def L4514 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x z) x)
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

theorem c3010_71_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L71 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v0) v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v2 (op v0 v0) v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 v0)) v0)))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op (op v0 (op v0 v0)) v0) v0 v0 v0)))) (derived1 (op (op v0 (op v0 v0)) v0) v1 v2))
  exact (Eq.symm (derived4 y (op x (op z w)) x))
#print axioms c3010_71_prove

theorem c71_3367_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L3367 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_3367_prove

theorem c3010_3367_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L3367 A op) := fun A op h => c71_3367_prove A op (c3010_71_prove A op h)
#print axioms c3010_3367_prove

theorem c71_4235_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L4235 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_4235_prove

theorem c3010_4235_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L4235 A op) := fun A op h => c71_4235_prove A op (c3010_71_prove A op h)
#print axioms c3010_4235_prove

theorem c71_3351_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L3351 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_3351_prove

theorem c3010_3351_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L3351 A op) := fun A op h => c71_3351_prove A op (c3010_71_prove A op h)
#print axioms c3010_3351_prove

theorem c71_878_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L878 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_878_prove

theorem c3010_878_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L878 A op) := fun A op h => c71_878_prove A op (c3010_71_prove A op h)
#print axioms c3010_878_prove

theorem c71_1774_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L1774 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_1774_prove

theorem c3010_1774_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L1774 A op) := fun A op h => c71_1774_prove A op (c3010_71_prove A op h)
#print axioms c3010_1774_prove

theorem c71_630_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L630 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_630_prove

theorem c3010_630_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L630 A op) := fun A op h => c71_630_prove A op (c3010_71_prove A op h)
#print axioms c3010_630_prove

theorem c71_827_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L827 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_827_prove

theorem c3010_827_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L827 A op) := fun A op h => c71_827_prove A op (c3010_71_prove A op h)
#print axioms c3010_827_prove

theorem c71_4514_prove : (∀ (A : Type) (op : A → A → A), L71 A op → L4514 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p p)))) := h (op p p) p p p
    have step1 : p = (op p (op p (op p p))) := h p p p p
    have step2 : (op p (op p (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op q (op p p)) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step5 : (op q (op p (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step2)) (Eq.symm step0))
    have step6 : p = (op q (op p (op p p))) := h p p q p
    have step7 : (op p (op q (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step5)) (Eq.symm step6))
    have step8 : q = (op p (op q (op p p))) := h p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step7)) (Eq.symm step8))
  exact collapse _ _
#print axioms c71_4514_prove

theorem c3010_4514_prove : (∀ (A : Type) (op : A → A → A), L3010 A op → L4514 A op) := fun A op h => c71_4514_prove A op (c3010_71_prove A op h)
#print axioms c3010_4514_prove
