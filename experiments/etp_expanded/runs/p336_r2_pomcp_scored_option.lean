import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L92 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z z)))
def L345 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x w))
def L349 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y w))
def L1618 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op w x)))
def L2960 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) y) x)
def L2968 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y z)) w) x)
def L3687 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y y) (op y x))
def L3706 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) (op w x))
def L4008 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op y x)) w)
def L4375 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op w (op y u))
def L4469 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op (op x x) x)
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

theorem c4008_349_prove : (∀ (A : Type) (op : A → A → A), L4008 A op → L349 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op v4 v3) v0 v1 v0)))) (Eq.symm (h v2 v3 v4 (op v0 (op v1 v0)))))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived1 v0 (op v1 v0) v0 v2 v3))
  exact (derived7 x y z (op y w))
#print axioms c4008_349_prove

theorem c349_4469_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L4469 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v4)))) (Eq.symm (h (op v2 v0) v3 v4 v0)))
  exact (derived2 x y y (op x x) x)
#print axioms c349_4469_prove

theorem c4008_4469_prove : (∀ (A : Type) (op : A → A → A), L4008 A op → L4469 A op) := fun A op h => c349_4469_prove A op (c4008_349_prove A op h)
#print axioms c4008_4469_prove

theorem c349_3706_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L3706 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v4)))) (Eq.symm (h (op v2 v0) v3 v4 v0)))
  exact (Eq.symm (derived2 (op y z) w x x x))
#print axioms c349_3706_prove

theorem c4008_3706_prove : (∀ (A : Type) (op : A → A → A), L4008 A op → L3706 A op) := fun A op h => c349_3706_prove A op (c4008_349_prove A op h)
#print axioms c4008_3706_prove

theorem c349_3687_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L3687 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v4)))) (Eq.symm (h (op v2 v0) v3 v4 v0)))
  exact (Eq.symm (derived2 (op y y) y x x x))
#print axioms c349_3687_prove

theorem c4008_3687_prove : (∀ (A : Type) (op : A → A → A), L4008 A op → L3687 A op) := fun A op h => c349_3687_prove A op (c4008_349_prove A op h)
#print axioms c4008_3687_prove

theorem c349_4375_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L4375 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v4)))) (Eq.symm (h (op v2 v0) v3 v4 v0)))
  exact (derived2 x y z w (op y u))
#print axioms c349_4375_prove

theorem c4008_4375_prove : (∀ (A : Type) (op : A → A → A), L4008 A op → L4375 A op) := fun A op h => c349_4375_prove A op (c4008_349_prove A op h)
#print axioms c4008_4375_prove

theorem c41_4375_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4375 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y z) w (op y u))
#print axioms c41_4375_prove

theorem c4008_41_prove : (∀ (A : Type) (op : A → A → A), L4008 A op → L41 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op v4 v3) v0 v1 v0)))) (Eq.symm (h v2 v3 v4 (op v0 (op v1 v0)))))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived1 v0 (op v1 v0) v0 v2 v3))
  exact (derived7 x x y z)
#print axioms c4008_41_prove

theorem c4008_2968_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4008 A op → L2968 A op) := by
  intro claim
  exact (by unfold L2968; decide : ¬ L2968 Bool m0) (claim Bool m0 (by unfold L4008; decide))
#print axioms c4008_2968_disprove

theorem c4008_92_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4008 A op → L92 A op) := by
  intro claim
  exact (by unfold L92; decide : ¬ L92 Bool m0) (claim Bool m0 (by unfold L4008; decide))
#print axioms c4008_92_disprove

theorem c345_3706_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L3706 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (derived2 x x (op y z) w x)
#print axioms c345_3706_prove

theorem c4008_345_prove : (∀ (A : Type) (op : A → A → A), L4008 A op → L345 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op v4 v3) v0 v1 v0)))) (Eq.symm (h v2 v3 v4 (op v0 (op v1 v0)))))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived1 v0 (op v1 v0) v0 v2 v3))
  exact (derived7 x y z (op x w))
#print axioms c4008_345_prove

theorem c41_4469_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4469 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y y) (op x x) x)
#print axioms c41_4469_prove

theorem c4008_2960_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4008 A op → L2960 A op) := by
  intro claim
  exact (by unfold L2960; decide : ¬ L2960 Bool m0) (claim Bool m0 (by unfold L4008; decide))
#print axioms c4008_2960_disprove

theorem c345_4375_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L4375 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (derived2 x (op y z) w y u)
#print axioms c345_4375_prove

theorem c345_3687_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L3687 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (derived2 x x (op y y) y x)
#print axioms c345_3687_prove

theorem c4008_1618_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4008 A op → L1618 A op) := by
  intro claim
  exact (by unfold L1618; decide : ¬ L1618 Bool m0) (claim Bool m0 (by unfold L4008; decide))
#print axioms c4008_1618_disprove
