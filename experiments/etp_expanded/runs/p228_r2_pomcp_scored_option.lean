import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L499 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op x (op z (op w u))))
def L693 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op z y) w)))
def L946 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z x) (op x w)))
def L1480 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op x (op x z)))
def L1728 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op (op y x) x))
def L2292 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op x x))) z)
def L2706 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) (op y x)) x)
def L3136 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) z) w) z)
def L3439 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op y u)))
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

theorem c499_7_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p (op p p))))) := h (op p p) p p p p
    have step1 : p = (op p (op p (op p (op p p)))) := h p p p p p
    have step2 : (op p (op p (op p (op p (op p p))))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op p (op p p)) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op q (op p (op p p))) = (op q (op p p)) := congr (congrArg op rfl) step3
    have step5 : (op p (op p (op p p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))
    have step6 : (op q (op p (op p (op p p)))) = (op q (op p p)) := congr (congrArg op rfl) step5
    have step7 : p = (op q (op p (op p (op p p)))) := h p p p q p
    have step8 : (op p (op q (op p (op p p)))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step6)) (Eq.symm step7))
    have step9 : q = (op p (op q (op p (op p p)))) := h p p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step8)) (Eq.symm step9))
  exact collapse _ _
#print axioms c499_7_prove

theorem c7_693_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L693 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_693_prove

theorem c499_693_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L693 A op) := fun A op h => c7_693_prove A op (c499_7_prove A op h)
#print axioms c499_693_prove

theorem c7_2706_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2706 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2706_prove

theorem c499_2706_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L2706 A op) := fun A op h => c7_2706_prove A op (c499_7_prove A op h)
#print axioms c499_2706_prove

theorem c7_1728_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1728 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1728_prove

theorem c499_1728_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L1728 A op) := fun A op h => c7_1728_prove A op (c499_7_prove A op h)
#print axioms c499_1728_prove

theorem c7_1480_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1480 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1480_prove

theorem c499_1480_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L1480 A op) := fun A op h => c7_1480_prove A op (c499_7_prove A op h)
#print axioms c499_1480_prove

theorem c7_2292_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2292 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2292_prove

theorem c499_2292_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L2292 A op) := fun A op h => c7_2292_prove A op (c499_7_prove A op h)
#print axioms c499_2292_prove

theorem c7_946_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L946 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_946_prove

theorem c499_946_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L946 A op) := fun A op h => c7_946_prove A op (c499_7_prove A op h)
#print axioms c499_946_prove

theorem c7_3439_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3439 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3439_prove

theorem c499_3439_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L3439 A op) := fun A op h => c7_3439_prove A op (c499_7_prove A op h)
#print axioms c499_3439_prove

theorem c7_3136_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3136 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3136_prove

theorem c499_3136_prove : (∀ (A : Type) (op : A → A → A), L499 A op → L3136 A op) := fun A op h => c7_3136_prove A op (c499_7_prove A op h)
#print axioms c499_3136_prove
