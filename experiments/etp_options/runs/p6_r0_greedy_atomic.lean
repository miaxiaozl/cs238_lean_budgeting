import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L345 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x w))
def L358 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w u))
def L410 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) u)
def L3267 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op x (op y (op z w)))
def L3416 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z (op x w)))
def L4183 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) z) y)
def L4368 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op y (op w u))
def L4522 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op x w) u)
def L4556 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op z w) u)
def L4561 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op w x) u)
def L4566 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op w y) u)
def L4629 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x y) x) = (op (op x y) y)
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

theorem c4561_4629_prove : (∀ (A : Type) (op : A → A → A), L4561 A op → L4629 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op (op v3 v1) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (h v2 v0 v1 v0 v0)) (h v4 v3 v1 v0 v0))
  exact (derived2 x y x x y)
#print axioms c4561_4629_prove

theorem c410_4368_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4368 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x (op y z) y (op w u))
#print axioms c410_4368_prove

theorem c345_4368_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L4368 A op) := by
  intro A op h u w x y z
  exact (Eq.symm (h z y (op w u) x))
#print axioms c345_4368_prove

theorem c345_4566_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L4566 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (Eq.symm (derived2 (op w y) u x y z))
#print axioms c345_4566_prove

theorem c410_3416_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L3416 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y z (op z (op x w)))
#print axioms c410_3416_prove

theorem c345_4629_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L4629 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 (op x y) x y)
#print axioms c345_4629_prove

theorem c358_4183_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L4183 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y (op (op y z) z) y)
#print axioms c358_4183_prove

theorem c410_3267_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L3267 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x x x (op y (op z w)))
#print axioms c410_3267_prove

theorem c410_4629_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4629 A op) := by
  intro A op h x y
  exact (h y y (op x y) x x)
#print axioms c410_4629_prove

theorem c358_4368_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L4368 A op) := by
  intro A op h u w x y z
  exact (h u w x (op y z) y)
#print axioms c358_4368_prove

theorem c345_4183_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L4183 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v2))) (derived1 v2 (op v0 v0) v3))
  exact (derived5 x y (op (op y z) z) y)
#print axioms c345_4183_prove

theorem c410_4556_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4556 A op) := by
  intro A op h u w x y z
  exact (h u w x (op y z) z)
#print axioms c410_4556_prove

theorem c345_4556_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L4556 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (Eq.symm (derived2 (op z w) u x y z))
#print axioms c345_4556_prove

theorem c358_4566_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L4566 A op) := by
  intro A op h u w x y z
  exact (Eq.symm (h z y (op w y) u x))
#print axioms c358_4566_prove

theorem c410_4566_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4566 A op) := by
  intro A op h u w x y z
  exact (h u y x (op y z) w)
#print axioms c410_4566_prove

theorem c358_3267_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L3267 A op) := by
  intro A op h w x y z
  exact (h (op z w) y x x x)
#print axioms c358_3267_prove

theorem c410_4183_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4183 A op) := by
  intro A op h x y z
  exact (h y z x y (op y z))
#print axioms c410_4183_prove

theorem c345_4522_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L4522 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (Eq.symm (derived2 (op x w) u x y z))
#print axioms c345_4522_prove

theorem c358_4556_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L4556 A op) := by
  intro A op h u w x y z
  exact (Eq.symm (h z y (op z w) u x))
#print axioms c358_4556_prove

theorem c345_3416_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L3416 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (derived2 x y z z (op x w))
#print axioms c345_3416_prove

theorem c358_4522_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L4522 A op) := by
  intro A op h u w x y z
  exact (Eq.symm (h z y (op x w) u x))
#print axioms c358_4522_prove

theorem c358_3416_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L3416 A op) := by
  intro A op h w x y z
  exact (h (op x w) z x y z)
#print axioms c358_3416_prove

theorem c358_4629_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L4629 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 (op x y) x (op x y) y)
#print axioms c358_4629_prove

theorem c345_3267_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L3267 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x x (op y (op z w)))
#print axioms c345_3267_prove

theorem c410_4522_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4522 A op) := by
  intro A op h u w x y z
  exact (h u w x (op y z) x)
#print axioms c410_4522_prove
