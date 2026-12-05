import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L98 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w u)))
def L330 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z z))
def L338 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z x))
def L1143 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op z w)) z))
def L1168 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y y)) y))
def L1177 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op y w)) z))
def L1405 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) y) x))
def L1422 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) u) z))
def L1900 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x y)) (op z x))
def L3465 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op y y) y))
def L3538 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op z z) z))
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

theorem c3538_1405_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3538 A op → L1405 A op) := by
  intro claim
  exact (by unfold L1405; decide : ¬ L1405 Bool m0) (claim Bool m0 (by unfold L3538; decide))
#print axioms c3538_1405_disprove

theorem c3538_42_prove : (∀ (A : Type) (op : A → A → A), L3538 A op → L42 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y z)
#print axioms c3538_42_prove

theorem c3538_330_prove : (∀ (A : Type) (op : A → A → A), L3538 A op → L330 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z z))
#print axioms c3538_330_prove

theorem c3538_3465_prove : (∀ (A : Type) (op : A → A → A), L3538 A op → L3465 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3538_3465_prove

theorem c3538_1900_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3538 A op → L1900 A op) := by
  intro claim
  exact (by unfold L1900; decide : ¬ L1900 Bool m0) (claim Bool m0 (by unfold L3538; decide))
#print axioms c3538_1900_disprove

theorem c3538_1168_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3538 A op → L1168 A op) := by
  intro claim
  exact (by unfold L1168; decide : ¬ L1168 Bool m0) (claim Bool m0 (by unfold L3538; decide))
#print axioms c3538_1168_disprove

theorem c3538_1177_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3538 A op → L1177 A op) := by
  intro claim
  exact (by unfold L1177; decide : ¬ L1177 Bool m0) (claim Bool m0 (by unfold L3538; decide))
#print axioms c3538_1177_disprove

theorem c3538_1143_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3538 A op → L1143 A op) := by
  intro claim
  exact (by unfold L1143; decide : ¬ L1143 Bool m0) (claim Bool m0 (by unfold L3538; decide))
#print axioms c3538_1143_disprove

theorem c3538_1422_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3538 A op → L1422 A op) := by
  intro claim
  exact (by unfold L1422; decide : ¬ L1422 Bool m0) (claim Bool m0 (by unfold L3538; decide))
#print axioms c3538_1422_disprove

theorem c3538_98_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3538 A op → L98 A op) := by
  intro claim
  exact (by unfold L98; decide : ¬ L98 Bool m0) (claim Bool m0 (by unfold L3538; decide))
#print axioms c3538_98_disprove

theorem c3538_338_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3538 A op → L338 A op) := by
  intro claim
  exact (by unfold L338; decide : ¬ L338 Bool m3) (claim Bool m3 (by unfold L3538; decide))
#print axioms c3538_338_disprove
