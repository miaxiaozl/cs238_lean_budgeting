import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L9 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x y))
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L47 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op x (op x x)))
def L256 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) x) y)
def L659 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op z z) z)))
def L1849 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y x)) (op x z))
def L2036 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) x) (op x y))
def L2037 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) x) (op y x))
def L2051 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) x) (op x y))
def L2690 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op z z)) w)
def L2867 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y x)) y) z)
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

theorem c9_47_prove : (∀ (A : Type) (op : A → A → A), L9 A op → L47 A op) := by
  intro A op h x
  exact (h x (op x x))
#print axioms c9_47_prove

theorem c4_2867_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2867 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole y) z)) (Eq.symm (h x (op y x))))) (Eq.symm (h (op x y) z))) (Eq.symm (h x y)))))
#print axioms c4_2867_prove

theorem c12_1849_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L1849 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op x z))) (Eq.symm (h x y x)))) (Eq.symm (h x x z)))))
#print axioms c12_1849_prove

theorem c12_2867_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L2867 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole y) z)) (Eq.symm (h x y x)))) (derived1 (op x y) z)) (derived1 x y))))
#print axioms c12_2867_prove

theorem c4_256_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L256 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x x) x) y))) (Eq.symm (h (op x x) x))) (Eq.symm (h x x)))))
#print axioms c4_256_prove

theorem c4_2051_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2051 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x y) x) (op x y)))) (congrArg (fun hole => (op hole x)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c4_2051_prove

theorem c4_2037_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2037 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x x) x) (op y x)))) (Eq.symm (h (op x x) x))) (Eq.symm (h x x)))))
#print axioms c4_2037_prove

theorem c4_2690_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2690 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole w)) (Eq.symm (h (op x y) (op z z))))) (congrArg (fun hole => (op hole w)) (Eq.symm (h x y)))) (Eq.symm (h x w)))))
#print axioms c4_2690_prove

theorem c4_47_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L47 A op) := by
  intro A op h x
  exact (h x (op x (op x x)))
#print axioms c4_47_prove

theorem c4_659_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L659 A op) := by
  intro A op h x y z
  exact (h x (op y (op (op z z) z)))
#print axioms c4_659_prove

theorem c4_1849_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1849 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op x z))) (Eq.symm (h x (op y x))))) (Eq.symm (h x (op x z))))))
#print axioms c4_1849_prove

theorem c12_47_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L47 A op) := by
  intro A op h x
  exact (h x x (op x x))
#print axioms c12_47_prove

theorem c12_2051_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L2051 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x y) x) x y))) (congrArg (fun hole => (op hole x)) (derived1 x y))) (derived1 x x))))
#print axioms c12_2051_prove

theorem c12_256_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L256 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (derived1 (op (op x x) x) y)) (derived1 (op x x) x)) (derived1 x x))))
#print axioms c12_256_prove

theorem c12_2037_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L2037 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x x) x) y x))) (derived1 (op x x) x)) (derived1 x x))))
#print axioms c12_2037_prove

theorem c12_659_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L659 A op) := by
  intro A op h x y z
  exact (h x y (op (op z z) z))
#print axioms c12_659_prove

theorem c12_2690_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L2690 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole w)) (Eq.symm (h (op x y) z z)))) (congrArg (fun hole => (op hole w)) (derived1 x y))) (derived1 x w))))
#print axioms c12_2690_prove
