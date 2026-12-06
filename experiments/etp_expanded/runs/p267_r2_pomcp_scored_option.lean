import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L824 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) (op x z)))
def L1217 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w u)) x))
def L1808 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w x) z))
def L2127 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) x) (op y x))
def L2189 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) y) (op z w))
def L2711 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op y y)) z)
def L3270 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x (op x z)))
def L3487 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op y z) x))
def L4190 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op y z) w) u)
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

theorem c2711_5_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L5 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 (op (op v2 v0) (op v2 v0)))))) (Eq.symm (h (op v2 v2) (op v2 v0) v1)))
  have derived4 : ∀ v0 v1 v2 : A, v0 = (op v1 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 (op (op v0 v0) (op v0 v0))))) (Eq.symm (derived1 v1 v2 (op (op v0 v0) (op v0 v0)))))
  exact (derived4 x y x)
#print axioms c2711_5_prove

theorem c5_2127_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2127 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op y x) (op (op y y) x)))) (Eq.symm (h x y)))))
#print axioms c5_2127_prove

theorem c2711_2127_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L2127 A op) := fun A op h => c5_2127_prove A op (c2711_5_prove A op h)
#print axioms c2711_2127_prove

theorem c5_1217_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1217 A op) := by
  intro A op h u w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h x (op z (op w u)))))) (Eq.symm (h x y)))))
#print axioms c5_1217_prove

theorem c2711_1217_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L1217 A op) := fun A op h => c5_1217_prove A op (c2711_5_prove A op h)
#print axioms c2711_1217_prove

theorem c2711_7_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L7 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 (op (op v2 v0) (op v2 v0)))))) (Eq.symm (h (op v2 v2) (op v2 v0) v1)))
  have derived4 : ∀ v0 v1 v2 : A, v0 = (op v1 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 (op (op v0 v0) (op v0 v0))))) (Eq.symm (derived1 v1 v2 (op (op v0 v0) (op v0 v0)))))
  exact (derived4 x y z)
#print axioms c2711_7_prove

theorem c7_1808_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1808 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1808_prove

theorem c2711_1808_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L1808 A op) := fun A op h => c7_1808_prove A op (c2711_7_prove A op h)
#print axioms c2711_1808_prove

theorem c7_3487_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3487 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3487_prove

theorem c2711_3487_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L3487 A op) := fun A op h => c7_3487_prove A op (c2711_7_prove A op h)
#print axioms c2711_3487_prove

theorem c7_4190_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4190 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4190_prove

theorem c2711_4190_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L4190 A op) := fun A op h => c7_4190_prove A op (c2711_7_prove A op h)
#print axioms c2711_4190_prove

theorem c7_824_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L824 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_824_prove

theorem c2711_824_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L824 A op) := fun A op h => c7_824_prove A op (c2711_7_prove A op h)
#print axioms c2711_824_prove

theorem c7_3270_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3270 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3270_prove

theorem c2711_3270_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L3270 A op) := fun A op h => c7_3270_prove A op (c2711_7_prove A op h)
#print axioms c2711_3270_prove

theorem c7_2189_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2189 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2189_prove

theorem c2711_2189_prove : (∀ (A : Type) (op : A → A → A), L2711 A op → L2189 A op) := fun A op h => c7_2189_prove A op (c2711_7_prove A op h)
#print axioms c2711_2189_prove
