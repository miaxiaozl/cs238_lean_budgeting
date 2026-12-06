import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L333 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op x y))
def L353 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z w))
def L384 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y x) x)
def L743 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op x x) w)))
def L1188 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op z z)) x))
def L1925 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y x)) (op y y))
def L2030 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op u y))
def L2266 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op y y))) x)
def L2971 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y z)) w) w)
def L3675 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y x) (op x y))
def L3749 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y x) (op x y))
def L4311 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op z (op w z))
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

theorem c4311_2266_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4311 A op → L2266 A op) := by
  intro claim
  exact (by unfold L2266; decide : ¬ L2266 Bool m0) (claim Bool m0 (by unfold L4311; decide))
#print axioms c4311_2266_disprove

theorem c4311_2030_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4311 A op → L2030 A op) := by
  intro claim
  exact (by unfold L2030; decide : ¬ L2030 Bool m0) (claim Bool m0 (by unfold L4311; decide))
#print axioms c4311_2030_disprove

theorem c4311_2971_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4311 A op → L2971 A op) := by
  intro claim
  exact (by unfold L2971; decide : ¬ L2971 Bool m0) (claim Bool m0 (by unfold L4311; decide))
#print axioms c4311_2971_disprove

theorem c4311_1188_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4311 A op → L1188 A op) := by
  intro claim
  exact (by unfold L1188; decide : ¬ L1188 Bool m0) (claim Bool m0 (by unfold L4311; decide))
#print axioms c4311_1188_disprove

theorem c4311_743_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4311 A op → L743 A op) := by
  intro claim
  exact (by unfold L743; decide : ¬ L743 Bool m0) (claim Bool m0 (by unfold L4311; decide))
#print axioms c4311_743_disprove

theorem c4311_1925_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4311 A op → L1925 A op) := by
  intro claim
  exact (by unfold L1925; decide : ¬ L1925 Bool m0) (claim Bool m0 (by unfold L4311; decide))
#print axioms c4311_1925_disprove

theorem c353_3675_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L3675 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x x (op y x) (op x y))
#print axioms c353_3675_prove

theorem c353_3749_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L3749 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y (op y x) (op x y))
#print axioms c353_3749_prove
