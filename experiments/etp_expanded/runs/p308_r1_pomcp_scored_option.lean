import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L202 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w u))
def L495 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z (op w x))))
def L672 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op x z) x)))
def L1355 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z x) y) z))
def L1756 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op x x) y))
def L3332 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op z (op y w)))
def L3431 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op x y)))
def L3714 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x x) (op y x))
def L4688 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) z) = (op (op z w) u)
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

theorem c7_495_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L495 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_495_prove

theorem c1756_7_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op (op (op v0 v0) v1) v2) v0) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op (op v0 v0) v1) v2) hole)) (Eq.symm (h v0 v1 v1)))) (Eq.symm (h v1 (op (op v0 v0) v1) v2)))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op v1 v1) v2)))) (derived1 v1 v2 (op (op v0 v0) (op v1 v1))))
  exact (Eq.symm (derived4 y z x))
#print axioms c1756_7_prove

theorem c1756_495_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L495 A op) := fun A op h => c7_495_prove A op (c1756_7_prove A op h)
#print axioms c1756_495_prove

theorem c7_202_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L202 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_202_prove

theorem c1756_202_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L202 A op) := fun A op h => c7_202_prove A op (c1756_7_prove A op h)
#print axioms c1756_202_prove

theorem c7_1355_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1355 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1355_prove

theorem c1756_1355_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L1355 A op) := fun A op h => c7_1355_prove A op (c1756_7_prove A op h)
#print axioms c1756_1355_prove

theorem c1756_672_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L672 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op (op (op v0 v0) v1) v2) v0) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op (op v0 v0) v1) v2) hole)) (Eq.symm (h v0 v1 v1)))) (Eq.symm (h v1 (op (op v0 v0) v1) v2)))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op v1 v1) v2)))) (derived1 v1 v2 (op (op v0 v0) (op v1 v1))))
  exact (Eq.symm (derived4 y (op x (op (op x z) x)) x))
#print axioms c1756_672_prove

theorem c1756_37_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L37 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op (op (op v0 v0) v1) v2) v0) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op (op v0 v0) v1) v2) hole)) (Eq.symm (h v0 v1 v1)))) (Eq.symm (h v1 (op (op v0 v0) v1) v2)))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op v1 v1) v2)))) (derived1 v1 v2 (op (op v0 v0) (op v1 v1))))
  exact (Eq.symm (derived4 (op y z) w x))
#print axioms c1756_37_prove

theorem c37_3714_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3714 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3714_prove

theorem c1756_3714_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L3714 A op) := fun A op h => c37_3714_prove A op (c1756_37_prove A op h)
#print axioms c1756_3714_prove

theorem c37_4688_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L4688 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_4688_prove

theorem c1756_4688_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L4688 A op) := fun A op h => c37_4688_prove A op (c1756_37_prove A op h)
#print axioms c1756_4688_prove

theorem c37_3431_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3431 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3431_prove

theorem c1756_3431_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L3431 A op) := fun A op h => c37_3431_prove A op (c1756_37_prove A op h)
#print axioms c1756_3431_prove

theorem c37_3332_prove : (∀ (A : Type) (op : A → A → A), L37 A op → L3332 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op (op p p) p) := h p p p p
    have step1 : q = (op (op p p) p) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c37_3332_prove

theorem c1756_3332_prove : (∀ (A : Type) (op : A → A → A), L1756 A op → L3332 A op) := fun A op h => c37_3332_prove A op (c1756_37_prove A op h)
#print axioms c1756_3332_prove
