import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L1215 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w w)) w))
def L1409 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) y) u))
def L1573 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op y x)))
def L2012 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op x w))
def L2133 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) x) (op z w))
def L3663 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x x) (op y z))
def L3882 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op x y)) z)
def L3950 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op x (op z w)) u)
def L4538 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op y w) w)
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

theorem c2133_3663_prove : (∀ (A : Type) (op : A → A → A), L2133 A op → L3663 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v0) (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v4 (op v0 v0) v0 v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 v0) v1)))
  exact (Eq.symm (derived3 x y z x x))
#print axioms c2133_3663_prove

theorem c2133_3882_prove : (∀ (A : Type) (op : A → A → A), L2133 A op → L3882 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v0) (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v4 (op v0 v0) v0 v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 v0) v1)))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 v0) = (op v1 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 (op v0 v0) v0 v0))) (derived3 (op v0 v0) v0 v0 v1 v2))
  exact (derived4 x (op y (op x y)) z)
#print axioms c2133_3882_prove

theorem c2133_4538_prove : (∀ (A : Type) (op : A → A → A), L2133 A op → L4538 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) (op v2 v3)) = v1 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole v1) (op v2 v3))) (Eq.symm (h v0 v0 v0 (op v0 v0))))) (Eq.symm (h v3 v1 (op (op v0 v0) v0) v2)))
  have derived8 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v4 v0 v0 v3)))) (derived2 (op (op v0 v0) v0) (op v3 v4) v1 v2))
  exact (derived8 x y z (op y w) w)
#print axioms c2133_4538_prove

theorem c2_3663_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3663 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3663_prove

theorem c22_3950_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L3950 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_3950_prove

theorem c7_1409_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1409 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1409_prove

theorem c2_3882_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3882 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3882_prove

theorem c2_1409_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1409 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1409_prove

theorem c22_2012_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L2012 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_2012_prove

theorem c2_1573_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1573 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1573_prove

theorem c7_2012_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2012 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2012_prove

theorem c7_1573_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1573 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1573_prove

theorem c2_1215_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1215 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1215_prove

theorem c7_4538_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4538 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4538_prove

theorem c7_3950_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3950 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3950_prove

theorem c22_1409_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L1409 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_1409_prove

theorem c7_1215_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1215 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1215_prove

theorem c22_1215_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L1215 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_1215_prove

theorem c7_3663_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3663 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3663_prove

theorem c22_4538_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L4538 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_4538_prove

theorem c2_2012_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2012 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2012_prove

theorem c2_4538_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4538 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4538_prove

theorem c22_1573_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L1573 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_1573_prove

theorem c2_3950_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3950 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3950_prove

theorem c7_3882_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3882 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3882_prove

theorem c22_3663_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L3663 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_3663_prove

theorem c22_3882_prove : (∀ (A : Type) (op : A → A → A), L22 A op → L3882 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p p
    have step1 : q = (op p (op p p)) := h p q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c22_3882_prove
