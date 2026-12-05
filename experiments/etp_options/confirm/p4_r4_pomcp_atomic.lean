import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L396 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) z)
def L405 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z z) w)
def L410 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) u)
def L3652 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op w w) u))
def L3819 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) (op x x))
def L4038 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op z w)) u)
def L4048 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w y)) u)
def L4053 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w z)) u)
def L4058 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w w)) u)
def L4393 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op (op y z) z)
def L4406 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op (op y x) y)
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

theorem c4058_405_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L405 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y (op z z) w)
#print axioms c4058_405_prove

theorem c405_4053_prove : (∀ (A : Type) (op : A → A → A), L405 A op → L4053 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y (op z (op w z)) u)
#print axioms c405_4053_prove

theorem c4058_4053_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L4053 A op) := fun A op h => c405_4053_prove A op (c4058_405_prove A op h)
#print axioms c4058_4053_prove

theorem c4058_46_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L46 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y z w)
#print axioms c4058_46_prove

theorem c405_4406_prove : (∀ (A : Type) (op : A → A → A), L405 A op → L4406 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x (op x y) (op y x) y)
#print axioms c405_4406_prove

theorem c4058_4406_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L4406 A op) := fun A op h => c405_4406_prove A op (c4058_405_prove A op h)
#print axioms c4058_4406_prove

theorem c4058_410_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L410 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y (op z w) u)
#print axioms c4058_410_prove

theorem c410_4393_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4393 A op) := by
  intro A op h x y z
  exact (h z z x (op x x) y)
#print axioms c410_4393_prove

theorem c4058_4393_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L4393 A op) := fun A op h => c410_4393_prove A op (c4058_410_prove A op h)
#print axioms c4058_4393_prove

theorem c410_4038_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4038 A op) := by
  intro A op h u w x y z
  exact (h u (op z w) x y z)
#print axioms c410_4038_prove

theorem c4058_4038_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L4038 A op) := fun A op h => c410_4038_prove A op (c4058_410_prove A op h)
#print axioms c4058_4038_prove

theorem c4058_396_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L396 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y (op z x) z)
#print axioms c4058_396_prove

theorem c4058_3819_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L3819 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y (op z z) (op x x))
#print axioms c4058_3819_prove

theorem c405_3652_prove : (∀ (A : Type) (op : A → A → A), L405 A op → L3652 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z (op (op w w) u))
#print axioms c405_3652_prove

theorem c4058_3652_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L3652 A op) := fun A op h => c405_3652_prove A op (c4058_405_prove A op h)
#print axioms c4058_3652_prove

theorem c405_4048_prove : (∀ (A : Type) (op : A → A → A), L405 A op → L4048 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y (op z (op w y)) u)
#print axioms c405_4048_prove

theorem c4058_4048_prove : (∀ (A : Type) (op : A → A → A), L4058 A op → L4048 A op) := fun A op h => c405_4048_prove A op (c4058_405_prove A op h)
#print axioms c4058_4048_prove
