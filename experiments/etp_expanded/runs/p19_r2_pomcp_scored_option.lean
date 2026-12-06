import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L8 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op x x))
def L258 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) y) y)
def L563 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op z y))))
def L781 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op z y) w)))
def L1020 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op (op x (op x x)) x))
def L1072 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x (op x x)) x))
def L1325 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op y y) y) x))
def L1374 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) z) x))
def L2055 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) x) (op y z))
def L2885 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x (op y z)) x) w)
def L4271 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op x (op y z))
def L4484 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op y y) z)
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

theorem c1374_8_prove : (∀ (A : Type) (op : A → A → A), L1374 A op → L8 A op) := by
  intro A op h x
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op (op (op v0 v1) v0) v2) (op (op v2 v1) v3)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op (op v0 v1) v0) v2) (op (op hole v1) v3))) (Eq.symm (h v2 v1 v0)))) (Eq.symm (h v3 (op (op (op v0 v1) v0) v2) v1)))
  have derived3 : ∀ v0 v1 : A, (op v0 (op v0 v1)) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v1))) (derived2 v0 v0 v0 v0))) (Eq.symm (h v1 v0 (op (op v0 v0) v0))))
  exact (Eq.symm (derived3 x x))
#print axioms c1374_8_prove

theorem c1374_2885_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1374 A op → L2885 A op) := by
  intro claim
  exact (by unfold L2885; decide : ¬ L2885 Bool m5) (claim Bool m5 (by unfold L1374; decide))
#print axioms c1374_2885_disprove

theorem c1374_1325_prove : (∀ (A : Type) (op : A → A → A), L1374 A op → L1325 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c1374_1325_prove

theorem c1374_1020_prove : (∀ (A : Type) (op : A → A → A), L1374 A op → L1020 A op) := by
  intro A op h x
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op (op (op v0 v1) v0) v2) (op (op v2 v1) v3)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op (op v0 v1) v0) v2) (op (op hole v1) v3))) (Eq.symm (h v2 v1 v0)))) (Eq.symm (h v3 (op (op (op v0 v1) v0) v2) v1)))
  have derived3 : ∀ v0 v1 : A, (op v0 (op v0 v1)) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v1))) (derived2 v0 v0 v0 v0))) (Eq.symm (h v1 v0 (op (op v0 v0) v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op hole x))) (derived3 x x))) (derived3 x x))))
#print axioms c1374_1020_prove

theorem c1374_2055_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1374 A op → L2055 A op) := by
  intro claim
  exact (by unfold L2055; decide : ¬ L2055 Bool m5) (claim Bool m5 (by unfold L1374; decide))
#print axioms c1374_2055_disprove

theorem c1374_563_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1374 A op → L563 A op) := by
  intro claim
  exact (by unfold L563; decide : ¬ L563 Bool m5) (claim Bool m5 (by unfold L1374; decide))
#print axioms c1374_563_disprove

theorem c1374_781_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1374 A op → L781 A op) := by
  intro claim
  exact (by unfold L781; decide : ¬ L781 Bool m5) (claim Bool m5 (by unfold L1374; decide))
#print axioms c1374_781_disprove

theorem c1374_258_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1374 A op → L258 A op) := by
  intro claim
  exact (by unfold L258; decide : ¬ L258 Bool m5) (claim Bool m5 (by unfold L1374; decide))
#print axioms c1374_258_disprove

theorem c1374_1072_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1374 A op → L1072 A op) := by
  intro claim
  exact (by unfold L1072; decide : ¬ L1072 Bool m6) (claim Bool m6 (by unfold L1374; decide))
#print axioms c1374_1072_disprove

theorem c1374_4271_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1374 A op → L4271 A op) := by
  intro claim
  exact (by unfold L4271; decide : ¬ L4271 Bool m5) (claim Bool m5 (by unfold L1374; decide))
#print axioms c1374_4271_disprove

theorem c1374_4484_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1374 A op → L4484 A op) := by
  intro claim
  exact (by unfold L4484; decide : ¬ L4484 Bool m5) (claim Bool m5 (by unfold L1374; decide))
#print axioms c1374_4484_disprove
