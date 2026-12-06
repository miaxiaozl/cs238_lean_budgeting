import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L3 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L99 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op (op x x) x))
def L928 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) (op x z)))
def L995 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op x y)))
def L1629 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) (op (op x x) x))
def L1764 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op x z) y))
def L2096 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) x) (op z w))
def L2648 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) (op x y)) z)
def L3985 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op z w)) z)
def L4449 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op y z) y)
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

theorem c7_2648_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2648 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2648_prove

theorem c995_99_prove : (∀ (A : Type) (op : A → A → A), L995 A op → L99 A op) := by
  intro A op h x
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 (op v1 v2)) v0) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v4 v0 (op v1 v2) v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 (op v1 v2)) v1)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived2 (op v3 v0) v0 v0 v1 v2))) (Eq.symm (h (op v0 v0) v3 v0 (op v3 v0))))
  exact (Eq.symm (derived5 x (op x x) x x))
#print axioms c995_99_prove

theorem c7_3985_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3985 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3985_prove

theorem c995_1629_prove : (∀ (A : Type) (op : A → A → A), L995 A op → L1629 A op) := by
  intro A op h x
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 (op v1 v2)) v0) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v4 v0 (op v1 v2) v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 (op v1 v2)) v1)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived2 (op v3 v0) v0 v0 v1 v2))) (Eq.symm (h (op v0 v0) v3 v0 (op v3 v0))))
  exact (Eq.symm (derived5 (op x x) (op x x) x x))
#print axioms c995_1629_prove

theorem c995_928_prove : (∀ (A : Type) (op : A → A → A), L995 A op → L928 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 (op v1 v2)) v0) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v4 v0 (op v1 v2) v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 (op v1 v2)) v1)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived2 (op v3 v0) v0 v0 v1 v2))) (Eq.symm (h (op v0 v0) v3 v0 (op v3 v0))))
  exact (Eq.symm (derived5 y (op y z) (op x z) x))
#print axioms c995_928_prove

theorem c7_2096_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2096 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2096_prove

theorem c3_99_prove : (∀ (A : Type) (op : A → A → A), L3 A op → L99 A op) := by
  intro A op h x
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op hole x))) (Eq.symm (h x)))) (congrArg (fun hole => (op x hole)) (Eq.symm (h x)))) (Eq.symm (h x)))))
#print axioms c3_99_prove

theorem c2_2648_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2648 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2648_prove

theorem c995_1764_prove : (∀ (A : Type) (op : A → A → A), L995 A op → L1764 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 (op v1 v2)) v0) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v4 v0 (op v1 v2) v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 (op v1 v2)) v1)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived2 (op v3 v0) v0 v0 v1 v2))) (Eq.symm (h (op v0 v0) v3 v0 (op v3 v0))))
  exact (Eq.symm (derived5 (op y z) (op x z) y x))
#print axioms c995_1764_prove

theorem c995_2096_prove : (∀ (A : Type) (op : A → A → A), L995 A op → L2096 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 (op v1 v2)) v0) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v4 v0 (op v1 v2) v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 (op v1 v2)) v1)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived2 (op v3 v0) v0 v0 v1 v2))) (Eq.symm (h (op v0 v0) v3 v0 (op v3 v0))))
  exact (Eq.symm (derived5 (op (op y x) x) z w x))
#print axioms c995_2096_prove

theorem c3_1629_prove : (∀ (A : Type) (op : A → A → A), L3 A op → L1629 A op) := by
  intro A op h x
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op (op x x) x))) (Eq.symm (h x)))) (congrArg (fun hole => (op x (op hole x))) (Eq.symm (h x)))) (congrArg (fun hole => (op x hole)) (Eq.symm (h x)))) (Eq.symm (h x)))))
#print axioms c3_1629_prove

theorem c2_3985_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3985 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3985_prove

theorem c995_4449_prove : (∀ (A : Type) (op : A → A → A), L995 A op → L4449 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 (op v1 v2)) v0) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v4 v0 (op v1 v2) v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 (op v1 v2)) v1)))
  have derived4 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v1 v0)))) (derived2 v1 (op v0 v0) (op v0 v1) v2 v3))
  exact (derived4 x (op y x) (op y z) y)
#print axioms c995_4449_prove

theorem c995_3985_prove : (∀ (A : Type) (op : A → A → A), L995 A op → L3985 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 (op v1 v2)) v0) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v4 v0 (op v1 v2) v3)))) (Eq.symm (h v2 (op v3 v4) (op v0 (op v1 v2)) v1)))
  have derived4 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v1 v0)))) (derived2 v1 (op v0 v0) (op v0 v1) v2 v3))
  exact (derived4 x y (op y (op z w)) z)
#print axioms c995_3985_prove

theorem c7_1629_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1629 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1629_prove

theorem c2_1629_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1629 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1629_prove

theorem c2_928_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L928 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_928_prove

theorem c2_4449_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4449 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4449_prove

theorem c2_2096_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2096 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2096_prove

theorem c2_99_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L99 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_99_prove

theorem c2_1764_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1764 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1764_prove

theorem c7_99_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L99 A op) := by
  intro A op h x
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_99_prove

theorem c7_1764_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1764 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1764_prove

theorem c7_4449_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4449 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4449_prove

theorem c7_928_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L928 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_928_prove
