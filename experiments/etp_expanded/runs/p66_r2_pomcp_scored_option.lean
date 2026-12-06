import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L332 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op x x))
def L389 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) z)
def L1050 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op y y)) z))
def L1234 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op x y) z) x))
def L2423 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w y))) w)
def L2629 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) z)) y)
def L2838 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w w)) z)
def L3721 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) (op x x))
def L4032 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op z z)) z)
def L4214 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) y) z)
def L4346 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op y (op z z))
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

theorem c4032_3721_prove : (∀ (A : Type) (op : A → A → A), L4032 A op → L3721 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y (op x y) (op x x))
#print axioms c4032_3721_prove

theorem c4032_332_prove : (∀ (A : Type) (op : A → A → A), L4032 A op → L332 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y y (op x x))
#print axioms c4032_332_prove

theorem c4032_389_prove : (∀ (A : Type) (op : A → A → A), L4032 A op → L389 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y (op y y) z)
#print axioms c4032_389_prove

theorem c389_4346_prove : (∀ (A : Type) (op : A → A → A), L389 A op → L4346 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 v1) v3 v2))
  exact (derived6 x (op y y) y (op z z))
#print axioms c389_4346_prove

theorem c4032_4346_prove : (∀ (A : Type) (op : A → A → A), L4032 A op → L4346 A op) := fun A op h => c389_4346_prove A op (c4032_389_prove A op h)
#print axioms c4032_4346_prove

theorem c389_4214_prove : (∀ (A : Type) (op : A → A → A), L389 A op → L4214 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 v1) v3 v2))
  exact (derived6 x y (op (op z y) y) z)
#print axioms c389_4214_prove

theorem c4032_4214_prove : (∀ (A : Type) (op : A → A → A), L4032 A op → L4214 A op) := fun A op h => c389_4214_prove A op (c4032_389_prove A op h)
#print axioms c4032_4214_prove

theorem c4032_44_prove : (∀ (A : Type) (op : A → A → A), L4032 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y y z)
#print axioms c4032_44_prove

theorem c4032_1234_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4032 A op → L1234 A op) := by
  intro claim
  exact (by unfold L1234; decide : ¬ L1234 Bool m0) (claim Bool m0 (by unfold L4032; decide))
#print axioms c4032_1234_disprove

theorem c44_3721_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3721 A op) := by
  intro A op h x y
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op x y) (op x x))
#print axioms c44_3721_prove

theorem c44_4346_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4346 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y y) y (op z z))
#print axioms c44_4346_prove

theorem c4032_2423_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4032 A op → L2423 A op) := by
  intro claim
  exact (by unfold L2423; decide : ¬ L2423 Bool m0) (claim Bool m0 (by unfold L4032; decide))
#print axioms c4032_2423_disprove

theorem c4032_2838_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4032 A op → L2838 A op) := by
  intro claim
  exact (by unfold L2838; decide : ¬ L2838 Bool m0) (claim Bool m0 (by unfold L4032; decide))
#print axioms c4032_2838_disprove

theorem c4032_2629_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4032 A op → L2629 A op) := by
  intro claim
  exact (by unfold L2629; decide : ¬ L2629 Bool m0) (claim Bool m0 (by unfold L4032; decide))
#print axioms c4032_2629_disprove

theorem c389_3721_prove : (∀ (A : Type) (op : A → A → A), L389 A op → L3721 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 v1) v3 v2))
  exact (derived6 x y (op x y) (op x x))
#print axioms c389_3721_prove

theorem c4032_1050_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4032 A op → L1050 A op) := by
  intro claim
  exact (by unfold L1050; decide : ¬ L1050 Bool m0) (claim Bool m0 (by unfold L4032; decide))
#print axioms c4032_1050_disprove
