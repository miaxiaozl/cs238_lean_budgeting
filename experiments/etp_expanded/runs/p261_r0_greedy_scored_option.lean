import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L200 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w z))
def L597 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op y u))))
def L767 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y z) z)))
def L923 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y y) (op z y)))
def L2180 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) (op x z))
def L2263 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op y x))) x)
def L2326 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op x (op z w))) u)
def L3111 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) x) z) w)
def L3117 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) y) y) z)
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

theorem c3117_2263_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L2263 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op (op v1 v0) v1)) v2) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op (op v1 v0) v1)) v2)) (Eq.symm (h v0 v1 (op (op v1 v0) v1))))) (Eq.symm (h v1 (op (op v1 v0) v1) v2)))
  have derived2 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op (op v2 (op (op (op v0 v0) v0) v0)) v2))))) (derived1 (op (op (op v0 v0) v0) v0) v2 v1))
  exact (Eq.symm (derived2 (op x (op y (op y x))) x x))
#print axioms c3117_2263_prove

theorem c3117_20_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L20 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op (op v1 v0) v1)) v2) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op (op v1 v0) v1)) v2)) (Eq.symm (h v0 v1 (op (op v1 v0) v1))))) (Eq.symm (h v1 (op (op v1 v0) v1) v2)))
  have derived2 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op (op v2 (op (op (op v0 v0) v0) v0)) v2))))) (derived1 (op (op (op v0 v0) v0) v0) v2 v1))
  exact (Eq.symm (derived2 y (op z y) x))
#print axioms c3117_20_prove

theorem c20_597_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L597 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_597_prove

theorem c3117_597_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L597 A op) := fun A op h => c20_597_prove A op (c3117_20_prove A op h)
#print axioms c3117_597_prove

theorem c20_200_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L200 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_200_prove

theorem c3117_200_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L200 A op) := fun A op h => c20_200_prove A op (c3117_20_prove A op h)
#print axioms c3117_200_prove

theorem c20_767_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L767 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_767_prove

theorem c3117_767_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L767 A op) := fun A op h => c20_767_prove A op (c3117_20_prove A op h)
#print axioms c3117_767_prove

theorem c20_2326_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L2326 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_2326_prove

theorem c3117_2326_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L2326 A op) := fun A op h => c20_2326_prove A op (c3117_20_prove A op h)
#print axioms c3117_2326_prove

theorem c20_3111_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L3111 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_3111_prove

theorem c3117_3111_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L3111 A op) := fun A op h => c20_3111_prove A op (c3117_20_prove A op h)
#print axioms c3117_3111_prove

theorem c20_2180_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L2180 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_2180_prove

theorem c3117_2180_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L2180 A op) := fun A op h => c20_2180_prove A op (c3117_20_prove A op h)
#print axioms c3117_2180_prove

theorem c20_923_prove : (∀ (A : Type) (op : A → A → A), L20 A op → L923 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p p)) := h p p p
    have step1 : q = (op p (op p p)) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c20_923_prove

theorem c3117_923_prove : (∀ (A : Type) (op : A → A → A), L3117 A op → L923 A op) := fun A op h => c20_923_prove A op (c3117_20_prove A op h)
#print axioms c3117_923_prove
