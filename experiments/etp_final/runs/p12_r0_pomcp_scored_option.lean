import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L228 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y x)) x)
def L341 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z w))
def L688 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op z x) z)))
def L1747 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op z z) y))
def L1944 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y z)) (op x w))
def L2038 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) x) (op y y))
def L2235 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op u w))
def L3420 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z (op y w)))
def L3818 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z y) (op w u))
def L3977 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z y)) z)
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

theorem c3977_228_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3977 A op → L228 A op) := by
  intro claim
  exact (by unfold L228; decide : ¬ L228 Bool m0) (claim Bool m0 (by unfold L3977; decide))
#print axioms c3977_228_disprove

theorem c3977_46_prove : (∀ (A : Type) (op : A → A → A), L3977 A op → L46 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 (op v3 v1)) v3 v2))
  exact (derived7 x y z w)
#print axioms c3977_46_prove

theorem c46_3818_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3818 A op) := by
  intro A op h u w x y z
  exact (h (op w u) x y (op z y))
#print axioms c46_3818_prove

theorem c3977_3818_prove : (∀ (A : Type) (op : A → A → A), L3977 A op → L3818 A op) := fun A op h => c46_3818_prove A op (c3977_46_prove A op h)
#print axioms c3977_3818_prove

theorem c46_3420_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3420 A op) := by
  intro A op h w x y z
  exact (h (op z (op y w)) x y z)
#print axioms c46_3420_prove

theorem c3977_3420_prove : (∀ (A : Type) (op : A → A → A), L3977 A op → L3420 A op) := fun A op h => c46_3420_prove A op (c3977_46_prove A op h)
#print axioms c3977_3420_prove

theorem c3977_41_prove : (∀ (A : Type) (op : A → A → A), L3977 A op → L41 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 (op v3 v1)) v3 v2))
  exact (derived7 x x y z)
#print axioms c3977_41_prove

theorem c3977_341_prove : (∀ (A : Type) (op : A → A → A), L3977 A op → L341 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 (op v3 v1)) v3 v2))
  exact (derived7 x y y (op z w))
#print axioms c3977_341_prove

theorem c341_3818_prove : (∀ (A : Type) (op : A → A → A), L341 A op → L3818 A op) := by
  intro A op h u w x y z
  have derived4 : ∀ v0 v1 v2 v3 v4 v5 : A, (op v0 v1) = (op (op v2 v3) (op v4 v5)) := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v2))) (h v5 v1 (op v2 v3) v4))
  exact (derived4 x y z y w u)
#print axioms c341_3818_prove

theorem c41_3420_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3420 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op z (op y w)))
#print axioms c41_3420_prove

theorem c41_3818_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3818 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op z y) (op w u))
#print axioms c41_3818_prove

theorem c341_3420_prove : (∀ (A : Type) (op : A → A → A), L341 A op → L3420 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived5 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v4 v0 v1 v3))) (derived1 v1 (op v3 v4) v2))
  exact (derived5 x y z z (op y w))
#print axioms c341_3420_prove

theorem c3977_2235_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3977 A op → L2235 A op) := by
  intro claim
  exact (by unfold L2235; decide : ¬ L2235 Bool m0) (claim Bool m0 (by unfold L3977; decide))
#print axioms c3977_2235_disprove

theorem c3977_2038_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3977 A op → L2038 A op) := by
  intro claim
  exact (by unfold L2038; decide : ¬ L2038 Bool m0) (claim Bool m0 (by unfold L3977; decide))
#print axioms c3977_2038_disprove

theorem c3977_1747_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3977 A op → L1747 A op) := by
  intro claim
  exact (by unfold L1747; decide : ¬ L1747 Bool m0) (claim Bool m0 (by unfold L3977; decide))
#print axioms c3977_1747_disprove

theorem c3977_1944_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3977 A op → L1944 A op) := by
  intro claim
  exact (by unfold L1944; decide : ¬ L1944 Bool m0) (claim Bool m0 (by unfold L3977; decide))
#print axioms c3977_1944_disprove

theorem c3977_688_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3977 A op → L688 A op) := by
  intro claim
  exact (by unfold L688; decide : ¬ L688 Bool m0) (claim Bool m0 (by unfold L3977; decide))
#print axioms c3977_688_disprove
