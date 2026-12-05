import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L273 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) y) x)
def L283 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) y) x)
def L294 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) x)
def L298 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) x)
def L694 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op z z) x)))
def L1004 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op z x)))
def L1924 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y x)) (op y x))
def L2493 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x x) x)) x)
def L2912 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op x y)) y) x)
def L2939 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op y x)) y) x)
def L3115 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y x) y) y) x)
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

theorem c294_283_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L283 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c294_283_prove

theorem c294_273_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L273 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c294_273_prove

theorem c5_2493_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2493 A op) := by
  intro A op h x y
  exact (h x (op y (op (op x x) x)))
#print axioms c5_2493_prove

theorem c294_5_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L5 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op v0 v1) v0 v1)))) (Eq.symm (h v2 (op v0 v1) v0)))
  have derived3 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (derived1 (op (op v0 v0) v0) v0 v1))
  exact (Eq.symm (derived3 y x))
#print axioms c294_5_prove

theorem c294_2493_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L2493 A op) := fun A op h => c5_2493_prove A op (c294_5_prove A op h)
#print axioms c294_2493_prove

theorem c294_3115_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L3115 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op v0 v1) v0 v1)))) (Eq.symm (h v2 (op v0 v1) v0)))
  exact (Eq.symm (derived1 (op (op y x) y) y x))
#print axioms c294_3115_prove

theorem c5_298_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L298 A op) := by
  intro A op h x y z
  exact (h x (op (op y z) z))
#print axioms c5_298_prove

theorem c294_298_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L298 A op) := fun A op h => c5_298_prove A op (c294_5_prove A op h)
#print axioms c294_298_prove

theorem c5_2939_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2939 A op) := by
  intro A op h x y
  exact (h x (op (op y (op y x)) y))
#print axioms c5_2939_prove

theorem c294_2939_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L2939 A op) := fun A op h => c5_2939_prove A op (c294_5_prove A op h)
#print axioms c294_2939_prove

theorem c5_2912_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2912 A op) := by
  intro A op h x y
  exact (h x (op (op y (op x y)) y))
#print axioms c5_2912_prove

theorem c294_2912_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L2912 A op) := fun A op h => c5_2912_prove A op (c294_5_prove A op h)
#print axioms c294_2912_prove

theorem c5_1924_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1924 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op y x) (op y (op y x))))) (Eq.symm (h x y)))))
#print axioms c5_1924_prove

theorem c294_1924_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L1924 A op) := fun A op h => c5_1924_prove A op (c294_5_prove A op h)
#print axioms c294_1924_prove

theorem c5_694_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L694 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op x hole))) (Eq.symm (h x (op z z))))) (Eq.symm (h (op x x) y))) (Eq.symm (h x x)))))
#print axioms c5_694_prove

theorem c294_694_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L694 A op) := fun A op h => c5_694_prove A op (c294_5_prove A op h)
#print axioms c294_694_prove

theorem c5_1004_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1004 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h (op z x) (op z w))))) (congrArg (fun hole => (op y hole)) (Eq.symm (h x z)))) (Eq.symm (h x y)))))
#print axioms c5_1004_prove

theorem c294_1004_prove : (∀ (A : Type) (op : A → A → A), L294 A op → L1004 A op) := fun A op h => c5_1004_prove A op (c294_5_prove A op h)
#print axioms c294_1004_prove
