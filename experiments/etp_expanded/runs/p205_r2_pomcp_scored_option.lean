import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L341 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z w))
def L366 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y x) z)
def L1107 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op z w)) w))
def L1503 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op y y)))
def L1899 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x y)) (op y z))
def L3208 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) y) w) w)
def L3394 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x (op w w)))
def L3460 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op (op x y) z))
def L3682 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y x) (op z z))
def L3730 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x y) (op z w))
def L4207 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z x) w) u)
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

theorem c3394_3460_prove : (∀ (A : Type) (op : A → A → A), L3394 A op → L3460 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  exact (derived1 x x (op (op x y) z))
#print axioms c3394_3460_prove

theorem c3394_341_prove : (∀ (A : Type) (op : A → A → A), L3394 A op → L341 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v2))) (derived1 v2 (op v0 (op v0 v0)) v3))
  exact (derived8 x y y (op z w))
#print axioms c3394_341_prove

theorem c341_3682_prove : (∀ (A : Type) (op : A → A → A), L341 A op → L3682 A op) := by
  intro A op h x y z
  have derived4 : ∀ v0 v1 v2 v3 v4 v5 : A, (op v0 v1) = (op (op v2 v3) (op v4 v5)) := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v2))) (h v5 v1 (op v2 v3) v4))
  exact (derived4 x x y x z z)
#print axioms c341_3682_prove

theorem c3394_3682_prove : (∀ (A : Type) (op : A → A → A), L3394 A op → L3682 A op) := fun A op h => c341_3682_prove A op (c3394_341_prove A op h)
#print axioms c3394_3682_prove

theorem c341_3730_prove : (∀ (A : Type) (op : A → A → A), L341 A op → L3730 A op) := by
  intro A op h w x y z
  have derived4 : ∀ v0 v1 v2 v3 v4 v5 : A, (op v0 v1) = (op (op v2 v3) (op v4 v5)) := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v2))) (h v5 v1 (op v2 v3) v4))
  exact (derived4 x y x y z w)
#print axioms c341_3730_prove

theorem c3394_3730_prove : (∀ (A : Type) (op : A → A → A), L3394 A op → L3730 A op) := fun A op h => c341_3730_prove A op (c3394_341_prove A op h)
#print axioms c3394_3730_prove

theorem c341_4207_prove : (∀ (A : Type) (op : A → A → A), L341 A op → L4207 A op) := by
  intro A op h u w x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (h u x y u)) (h u y (op u u) u)) (Eq.symm (Eq.trans (Eq.trans rfl (h u (op (op z x) w) u u)) (h u u (op u u) u))))
#print axioms c341_4207_prove

theorem c3394_4207_prove : (∀ (A : Type) (op : A → A → A), L3394 A op → L4207 A op) := fun A op h => c341_4207_prove A op (c3394_341_prove A op h)
#print axioms c3394_4207_prove

theorem c3394_46_prove : (∀ (A : Type) (op : A → A → A), L3394 A op → L46 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v2))) (derived1 v2 (op v0 (op v0 v0)) v3))
  exact (derived8 x y z w)
#print axioms c3394_46_prove

theorem c3394_366_prove : (∀ (A : Type) (op : A → A → A), L3394 A op → L366 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v2))) (derived1 v2 (op v0 (op v0 v0)) v3))
  exact (derived8 x x (op y x) z)
#print axioms c3394_366_prove

theorem c46_4207_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4207 A op) := by
  intro A op h u w x y z
  exact (h u x y (op (op z x) w))
#print axioms c46_4207_prove

theorem c46_3682_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3682 A op) := by
  intro A op h x y z
  exact (h (op z z) x x (op y x))
#print axioms c46_3682_prove

theorem c341_3460_prove : (∀ (A : Type) (op : A → A → A), L341 A op → L3460 A op) := by
  intro A op h x y z
  exact (h z x x (op x y))
#print axioms c341_3460_prove

theorem c366_3682_prove : (∀ (A : Type) (op : A → A → A), L366 A op → L3682 A op) := by
  intro A op h x y z
  exact (h x y (op z z))
#print axioms c366_3682_prove

theorem c3394_3208_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3394 A op → L3208 A op) := by
  intro claim
  exact (by unfold L3208; decide : ¬ L3208 Bool m0) (claim Bool m0 (by unfold L3394; decide))
#print axioms c3394_3208_disprove

theorem c3394_1107_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3394 A op → L1107 A op) := by
  intro claim
  exact (by unfold L1107; decide : ¬ L1107 Bool m0) (claim Bool m0 (by unfold L3394; decide))
#print axioms c3394_1107_disprove

theorem c46_3730_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3730 A op) := by
  intro A op h w x y z
  exact (h (op z w) x y (op x y))
#print axioms c46_3730_prove

theorem c3394_1899_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3394 A op → L1899 A op) := by
  intro claim
  exact (by unfold L1899; decide : ¬ L1899 Bool m0) (claim Bool m0 (by unfold L3394; decide))
#print axioms c3394_1899_disprove

theorem c3394_1503_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3394 A op → L1503 A op) := by
  intro claim
  exact (by unfold L1503; decide : ¬ L1503 Bool m0) (claim Bool m0 (by unfold L3394; decide))
#print axioms c3394_1503_disprove
