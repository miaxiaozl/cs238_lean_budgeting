import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L770 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op y w) y)))
def L1248 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op y y) x) x))
def L1554 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x (op x z)))
def L1871 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) (op y x))
def L1904 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) (op x x))
def L2609 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) z)) x)
def L2687 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z z)) x)
def L3039 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) w) x)
def L4452 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z x) x)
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

theorem c7_1871_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1871 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1871_prove

theorem c5_2609_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2609 A op) := by
  intro A op h x y z
  exact (h x (op y (op (op z z) z)))
#print axioms c5_2609_prove

theorem c5_4452_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4452 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h x y)))) (Eq.symm (h x x))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op z x))))))
#print axioms c5_4452_prove

theorem c7_2687_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2687 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2687_prove

theorem c5_1904_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1904 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) (op y (op x z))))) (Eq.symm (h x x)))))
#print axioms c5_1904_prove

theorem c34_1871_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L1871 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op y x) x (op y z)))) (derived1 y x))))
#print axioms c34_1871_prove

theorem c34_4452_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L4452 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (derived1 y x))) (derived1 x x)) (Eq.symm (Eq.trans rfl (Eq.symm (h x z x)))))
#print axioms c34_4452_prove

theorem c34_2609_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2609 A op) := by
  intro A op h x y z
  exact (h x y (op (op z z) z))
#print axioms c34_2609_prove

theorem c5_2687_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2687 A op) := by
  intro A op h x y z
  exact (h x (op (op x y) (op z z)))
#print axioms c5_2687_prove

theorem c34_1248_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L1248 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h x (op y y) x)))) (derived1 x x))))
#print axioms c34_1248_prove

theorem c7_2609_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2609 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2609_prove

theorem c34_2687_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2687 A op) := by
  intro A op h x y z
  exact (h x (op x y) (op z z))
#print axioms c34_2687_prove

theorem c7_4452_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4452 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4452_prove

theorem c7_770_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L770 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_770_prove

theorem c7_1904_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1904 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1904_prove

theorem c5_1248_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1248 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h x (op (op y y) x))))) (Eq.symm (h x x)))))
#print axioms c5_1248_prove

theorem c7_3039_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3039 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3039_prove

theorem c34_1904_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L1904 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) y (op x z)))) (derived1 x x))))
#print axioms c34_1904_prove

theorem c7_1248_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1248 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1248_prove

theorem c34_3039_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L3039 A op) := by
  intro A op h w x y z
  exact (h x (op y (op z w)) w)
#print axioms c34_3039_prove

theorem c5_3039_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3039 A op) := by
  intro A op h w x y z
  exact (h x (op (op y (op z w)) w))
#print axioms c5_3039_prove

theorem c5_1871_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1871 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op y x) (op x (op y z))))) (Eq.symm (h x y)))))
#print axioms c5_1871_prove
