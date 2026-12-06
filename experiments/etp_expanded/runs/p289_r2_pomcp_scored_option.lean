import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L154 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y y))
def L155 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y z))
def L712 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op x z) w)))
def L1301 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x z) y) z))
def L1395 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z z) w) x))
def L1439 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y (op z z)))
def L2315 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op z y))) y)
def L2632 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) z)) u)
def L2722 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op z y)) z)
def L3099 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x y) z) w) z)
def L3876 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op x (op y z)) w)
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

theorem c3099_2722_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3099 A op → L2722 A op) := by
  intro claim
  exact (by unfold L2722; decide : ¬ L2722 Bool m3) (claim Bool m3 (by unfold L3099; decide))
#print axioms c3099_2722_disprove

theorem c3099_2315_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3099 A op → L2315 A op) := by
  intro claim
  exact (by unfold L2315; decide : ¬ L2315 Bool m3) (claim Bool m3 (by unfold L3099; decide))
#print axioms c3099_2315_disprove

theorem c155_1439_prove : (∀ (A : Type) (op : A → A → A), L155 A op → L1439 A op) := by
  intro A op h x y z
  exact (h x y (op z z))
#print axioms c155_1439_prove

theorem c3099_3876_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3099 A op → L3876 A op) := by
  intro claim
  exact (by unfold L3876; decide : ¬ L3876 Bool m3) (claim Bool m3 (by unfold L3099; decide))
#print axioms c3099_3876_disprove

theorem c3099_1395_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3099 A op → L1395 A op) := by
  intro claim
  exact (by unfold L1395; decide : ¬ L1395 Bool m3) (claim Bool m3 (by unfold L3099; decide))
#print axioms c3099_1395_disprove

theorem c3099_2632_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3099 A op → L2632 A op) := by
  intro claim
  exact (by unfold L2632; decide : ¬ L2632 Bool m3) (claim Bool m3 (by unfold L3099; decide))
#print axioms c3099_2632_disprove

theorem c154_1439_prove : (∀ (A : Type) (op : A → A → A), L154 A op → L1439 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 v1)))) (Eq.symm (h v0 (op v1 v1))))
  exact (Eq.symm (derived1 x (op y (op z z))))
#print axioms c154_1439_prove

theorem c3099_1301_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3099 A op → L1301 A op) := by
  intro claim
  exact (by unfold L1301; decide : ¬ L1301 Bool m3) (claim Bool m3 (by unfold L3099; decide))
#print axioms c3099_1301_disprove

theorem c3099_712_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3099 A op → L712 A op) := by
  intro claim
  exact (by unfold L712; decide : ¬ L712 Bool m3) (claim Bool m3 (by unfold L3099; decide))
#print axioms c3099_712_disprove

theorem c24_1439_prove : (∀ (A : Type) (op : A → A → A), L24 A op → L1439 A op) := by
  intro A op h x y z
  exact (h x (op y (op z z)))
#print axioms c24_1439_prove
