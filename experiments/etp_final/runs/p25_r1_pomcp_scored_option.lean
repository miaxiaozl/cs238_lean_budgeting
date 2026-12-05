import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L142 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) x))
def L146 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) x))
def L739 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op y (op (op z w) u)))
def L1164 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y x)) y))
def L1410 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) z) x))
def L2719 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op z x)) w)
def L3173 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) z) w) z)
def L3357 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y (op y z)))
def L3767 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y y) (op z w))
def L4222 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z y) w) z)
def L4233 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) z) x)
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

theorem c1410_146_prove : (∀ (A : Type) (op : A → A → A), L1410 A op → L146 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v0 v1 (op (op (op (op v0 v0) v0) v1) v0) v0)))) (Eq.symm (h v0 v2 v0 (op (op (op v0 v0) v0) v1))))
  exact (Eq.symm (derived1 y (op z w) x))
#print axioms c1410_146_prove

theorem c1410_142_prove : (∀ (A : Type) (op : A → A → A), L1410 A op → L142 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v0 v1 (op (op (op (op v0 v0) v0) v1) v0) v0)))) (Eq.symm (h v0 v2 v0 (op (op (op v0 v0) v0) v1))))
  exact (Eq.symm (derived1 y (op z z) x))
#print axioms c1410_142_prove

theorem c1410_19_prove : (∀ (A : Type) (op : A → A → A), L1410 A op → L19 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v0 v1 (op (op (op (op v0 v0) v0) v1) v0) v0)))) (Eq.symm (h v0 v2 v0 (op (op (op v0 v0) v0) v1))))
  exact (Eq.symm (derived1 y z x))
#print axioms c1410_19_prove

theorem c1410_2719_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1410 A op → L2719 A op) := by
  intro claim
  exact (by unfold L2719; decide : ¬ L2719 Bool m5) (claim Bool m5 (by unfold L1410; decide))
#print axioms c1410_2719_disprove

theorem c1410_1164_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1410 A op → L1164 A op) := by
  intro claim
  exact (by unfold L1164; decide : ¬ L1164 Bool m5) (claim Bool m5 (by unfold L1410; decide))
#print axioms c1410_1164_disprove

theorem c1410_4233_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1410 A op → L4233 A op) := by
  intro claim
  exact (by unfold L4233; decide : ¬ L4233 Bool m5) (claim Bool m5 (by unfold L1410; decide))
#print axioms c1410_4233_disprove

theorem c1410_3173_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1410 A op → L3173 A op) := by
  intro claim
  exact (by unfold L3173; decide : ¬ L3173 Bool m5) (claim Bool m5 (by unfold L1410; decide))
#print axioms c1410_3173_disprove

theorem c1410_3767_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1410 A op → L3767 A op) := by
  intro claim
  exact (by unfold L3767; decide : ¬ L3767 Bool m5) (claim Bool m5 (by unfold L1410; decide))
#print axioms c1410_3767_disprove

theorem c1410_3357_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1410 A op → L3357 A op) := by
  intro claim
  exact (by unfold L3357; decide : ¬ L3357 Bool m5) (claim Bool m5 (by unfold L1410; decide))
#print axioms c1410_3357_disprove

theorem c1410_739_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1410 A op → L739 A op) := by
  intro claim
  exact (by unfold L739; decide : ¬ L739 Bool m5) (claim Bool m5 (by unfold L1410; decide))
#print axioms c1410_739_disprove

theorem c1410_4222_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1410 A op → L4222 A op) := by
  intro claim
  exact (by unfold L4222; decide : ¬ L4222 Bool m5) (claim Bool m5 (by unfold L1410; decide))
#print axioms c1410_4222_disprove
