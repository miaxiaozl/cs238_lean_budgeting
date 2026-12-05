import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L164 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z z))
def L1432 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y (op x y)))
def L2044 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) y) (op y y))
def L2048 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) y) (op z z))
def L2075 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) (op y y))
def L2080 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) (op z z))
def L2085 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) z) (op w w))
def L2463 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y x) z)) y)
def L2848 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op x x)) x) y)
def L3341 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op x (op z (op w u)))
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

theorem c2075_2044_prove : (∀ (A : Type) (op : A → A → A), L2075 A op → L2044 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v1)) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v1))) (Eq.symm (h v0 v2 v1)))) (Eq.symm (h (op v0 v2) v1 (op v2 v2))))
  have derived3 : ∀ v0 v1 v2 v3 : A, v0 = (op (op (op v0 v1) v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op (op v0 v1) v2) v1 v3))
  exact (derived3 x x y (op y y))
#print axioms c2075_2044_prove

theorem c2075_2085_prove : (∀ (A : Type) (op : A → A → A), L2075 A op → L2085 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v1)) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v1))) (Eq.symm (h v0 v2 v1)))) (Eq.symm (h (op v0 v2) v1 (op v2 v2))))
  have derived3 : ∀ v0 v1 v2 v3 : A, v0 = (op (op (op v0 v1) v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op (op v0 v1) v2) v1 v3))
  exact (derived3 x y z (op w w))
#print axioms c2075_2085_prove

theorem c2075_2080_prove : (∀ (A : Type) (op : A → A → A), L2075 A op → L2080 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v1)) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v1))) (Eq.symm (h v0 v2 v1)))) (Eq.symm (h (op v0 v2) v1 (op v2 v2))))
  have derived3 : ∀ v0 v1 v2 v3 : A, v0 = (op (op (op v0 v1) v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op (op v0 v1) v2) v1 v3))
  exact (derived3 x y z (op z z))
#print axioms c2075_2080_prove

theorem c2075_2048_prove : (∀ (A : Type) (op : A → A → A), L2075 A op → L2048 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v1)) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v1))) (Eq.symm (h v0 v2 v1)))) (Eq.symm (h (op v0 v2) v1 (op v2 v2))))
  have derived3 : ∀ v0 v1 v2 v3 : A, v0 = (op (op (op v0 v1) v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op (op v0 v1) v2) v1 v3))
  exact (derived3 x x y (op z z))
#print axioms c2075_2048_prove

theorem c2075_2848_prove : (∀ (A : Type) (op : A → A → A), L2075 A op → L2848 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v1)) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v1))) (Eq.symm (h v0 v2 v1)))) (Eq.symm (h (op v0 v2) v1 (op v2 v2))))
  have derived3 : ∀ v0 v1 v2 v3 : A, v0 = (op (op (op v0 v1) v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op (op v0 v1) v2) v1 v3))
  exact (derived3 x (op x x) x y)
#print axioms c2075_2848_prove

theorem c4_2463_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2463 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (Eq.symm (h x (op (op y x) z))))) (Eq.symm (h x y)))))
#print axioms c4_2463_prove

theorem c4_2080_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2080 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x y) z) (op z z)))) (Eq.symm (h (op x y) z))) (Eq.symm (h x y)))))
#print axioms c4_2080_prove

theorem c4_3341_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3341 A op) := by
  intro A op h u w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op z (op w u)))))))
#print axioms c4_3341_prove

theorem c4_164_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L164 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op z z)))) (Eq.symm (h x y)))))
#print axioms c4_164_prove

theorem c4_2085_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2085 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x y) z) (op w w)))) (Eq.symm (h (op x y) z))) (Eq.symm (h x y)))))
#print axioms c4_2085_prove

theorem c27_2463_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L2463 A op) := by
  intro A op h x y z
  exact (h x (op (op y x) z) y)
#print axioms c27_2463_prove

theorem c27_164_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L164 A op) := by
  intro A op h x y z
  exact (h x y (op z z))
#print axioms c27_164_prove

theorem c27_3341_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L3341 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 v0)))) (Eq.symm (h (op v0 v2) v0 v1)))
  exact (derived1 x y (op z (op w u)))
#print axioms c27_3341_prove

theorem c4_1432_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1432 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) (op y (op x y))))) (Eq.symm (h x x)))))
#print axioms c4_1432_prove

theorem c27_1432_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1432 A op) := by
  intro A op h x y
  exact (h x x (op y (op x y)))
#print axioms c27_1432_prove

theorem c4_2048_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2048 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x x) y) (op z z)))) (Eq.symm (h (op x x) y))) (Eq.symm (h x x)))))
#print axioms c4_2048_prove

theorem c4_2848_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2848 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole x) y)) (Eq.symm (h x (op x x))))) (Eq.symm (h (op x x) y))) (Eq.symm (h x x)))))
#print axioms c4_2848_prove
