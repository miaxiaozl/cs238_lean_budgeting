import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L105 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) y))
def L111 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) y))
def L125 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y x) y))
def L1019 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op y (op (op z w) (op u v)))
def L1039 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op x y)) y))
def L1042 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op x z)) y))
def L1230 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op x y) x) z))
def L1530 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op y (op y z)))
def L2123 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y x) z) (op w u))
def L3376 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z (op w z)))
def L3746 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) (op w w))
def L4509 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op x x) w)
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

theorem c1042_125_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1042 A op → L125 A op) := by
  intro claim
  exact (by unfold L125; decide : ¬ L125 Bool m4) (claim Bool m4 (by unfold L1042; decide))
#print axioms c1042_125_disprove

theorem c1042_1530_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1042 A op → L1530 A op) := by
  intro claim
  exact (by unfold L1530; decide : ¬ L1530 Bool m4) (claim Bool m4 (by unfold L1042; decide))
#print axioms c1042_1530_disprove

theorem c1042_4509_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1042 A op → L4509 A op) := by
  intro claim
  exact (by unfold L4509; decide : ¬ L4509 Bool m4) (claim Bool m4 (by unfold L1042; decide))
#print axioms c1042_4509_disprove

theorem c1042_3746_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1042 A op → L3746 A op) := by
  intro claim
  exact (by unfold L3746; decide : ¬ L3746 Bool m4) (claim Bool m4 (by unfold L1042; decide))
#print axioms c1042_3746_disprove

theorem c1042_1019_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1042 A op → L1019 A op) := by
  intro claim
  exact (by unfold L1019; decide : ¬ L1019 Bool m4) (claim Bool m4 (by unfold L1042; decide))
#print axioms c1042_1019_disprove

theorem c1042_3376_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1042 A op → L3376 A op) := by
  intro claim
  exact (by unfold L3376; decide : ¬ L3376 Bool m4) (claim Bool m4 (by unfold L1042; decide))
#print axioms c1042_3376_disprove

theorem c1042_2123_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1042 A op → L2123 A op) := by
  intro claim
  exact (by unfold L2123; decide : ¬ L2123 Bool m4) (claim Bool m4 (by unfold L1042; decide))
#print axioms c1042_2123_disprove

theorem c1042_1039_prove : (∀ (A : Type) (op : A → A → A), L1042 A op → L1039 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c1042_1039_prove

theorem c111_1230_prove : (∀ (A : Type) (op : A → A → A), L111 A op → L1230 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 (op (op (op v1 v2) v1) v3)) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h (op (op (op v1 v2) v1) v3) v1 v2)))) (Eq.symm (h v0 (op (op v1 v2) v1) v3)))
  exact (Eq.symm (derived2 x x y z))
#print axioms c111_1230_prove

theorem c1042_105_prove : (∀ (A : Type) (op : A → A → A), L1042 A op → L105 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op (op v1 v0) v1)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op (op v1 hole) v1))) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v0 v1 (op (op v0 (op v0 v0)) v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c1042_105_prove
