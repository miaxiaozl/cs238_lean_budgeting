import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L691 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op z y) y)))
def L1366 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) x) x))
def L1802 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op z w) y))
def L2548 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y y) z)) z)
def L3784 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op y z) (op w u))
def L4134 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x y) z) y)
def L4394 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x x)) = (op (op y z) w)
def L4395 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op (op x x) x)
def L4598 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) y) = (op (op x y) x)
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

theorem c2548_5_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L5 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2548_5_prove

theorem c5_4134_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4134 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op (op x y) z))))))
#print axioms c5_4134_prove

theorem c2548_4134_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L4134 A op) := fun A op h => c5_4134_prove A op (c2548_5_prove A op h)
#print axioms c2548_4134_prove

theorem c5_1366_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1366 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h x (op (op z y) x))))) (Eq.symm (h x y)))))
#print axioms c5_1366_prove

theorem c2548_1366_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L1366 A op) := fun A op h => c5_1366_prove A op (c2548_5_prove A op h)
#print axioms c2548_1366_prove

theorem c2548_1802_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L1802 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2548_1802_prove

theorem c2548_4598_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L4598 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2548_4598_prove

theorem c2_691_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L691 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_691_prove

theorem c2548_2_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L2 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2548_2_prove

theorem c2548_691_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L691 A op) := fun A op h => c2_691_prove A op (c2548_2_prove A op h)
#print axioms c2548_691_prove

theorem c2_4395_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4395 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4395_prove

theorem c2548_4395_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L4395 A op) := fun A op h => c2_4395_prove A op (c2548_2_prove A op h)
#print axioms c2548_4395_prove

theorem c2548_37_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L37 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p (op (op p p) p)) p) := h p p p
    have step1 : q = (op (op p (op (op p p) p)) p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c2548_37_prove

theorem c37_3784_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3784 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3784_prove

theorem c2548_3784_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L3784 A op) := fun A op h => c37_3784_prove A op (c2548_37_prove A op h)
#print axioms c2548_3784_prove

theorem c37_4394_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L4394 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_4394_prove

theorem c2548_4394_prove : (∀ (A : Type) (op : A → A → A), L2548 A op → L4394 A op) := fun A op h => c37_4394_prove A op (c2548_37_prove A op h)
#print axioms c2548_4394_prove
