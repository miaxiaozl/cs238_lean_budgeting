import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L298 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) x)
def L481 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op y (op z z))))
def L1309 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op x z) w) z))
def L1931 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y y)) (op x x))
def L1978 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) (op x w))
def L2199 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op y x))
def L2618 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) x)) x)
def L3821 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) (op x z))
def L4110 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y z) z) z)
def L4579 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op w u) z)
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

theorem c2618_4110_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2618 A op → L4110 A op) := by
  intro claim
  exact (by unfold L4110; decide : ¬ L4110 Bool m10) (claim Bool m10 (by unfold L2618; decide))
#print axioms c2618_4110_disprove

theorem c2618_1309_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2618 A op → L1309 A op) := by
  intro claim
  exact (by unfold L1309; decide : ¬ L1309 Bool m10) (claim Bool m10 (by unfold L2618; decide))
#print axioms c2618_1309_disprove

theorem c2618_481_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2618 A op → L481 A op) := by
  intro claim
  exact (by unfold L481; decide : ¬ L481 Bool m10) (claim Bool m10 (by unfold L2618; decide))
#print axioms c2618_481_disprove

theorem c2618_1978_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2618 A op → L1978 A op) := by
  intro claim
  exact (by unfold L1978; decide : ¬ L1978 Bool m10) (claim Bool m10 (by unfold L2618; decide))
#print axioms c2618_1978_disprove

theorem c2618_3821_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2618 A op → L3821 A op) := by
  intro claim
  exact (by unfold L3821; decide : ¬ L3821 Bool m10) (claim Bool m10 (by unfold L2618; decide))
#print axioms c2618_3821_disprove

theorem c298_2199_prove : (∀ (A : Type) (op : A → A → A), L298 A op → L2199 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op y x) y z))) (derived1 y x))))
#print axioms c298_2199_prove

theorem c298_1931_prove : (∀ (A : Type) (op : A → A → A), L298 A op → L1931 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived1 (op y (op y y)) (op x x))) (derived1 x x))))
#print axioms c298_1931_prove

theorem c5_1931_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1931 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) (op y (op y y))))) (Eq.symm (h x x)))))
#print axioms c5_1931_prove

theorem c5_2199_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2199 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op y x) (op (op y z) z)))) (Eq.symm (h x y)))))
#print axioms c5_2199_prove

theorem c5_4579_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4579 A op) := by
  intro A op h u w x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h z y)))) (Eq.symm (h z x))) (Eq.symm (Eq.trans rfl (Eq.symm (h z (op w u))))))
#print axioms c5_4579_prove

theorem c19_1931_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1931 A op) := by
  intro A op h x y
  exact (h x (op y (op y y)) x)
#print axioms c19_1931_prove

theorem c19_2199_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L2199 A op) := by
  intro A op h x y z
  exact (h x (op (op y z) z) y)
#print axioms c19_2199_prove

theorem c298_4579_prove : (∀ (A : Type) (op : A → A → A), L298 A op → L4579 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (derived1 y z))) (derived1 x z)) (Eq.symm (Eq.trans rfl (derived1 (op w u) z))))
#print axioms c298_4579_prove
