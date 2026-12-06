import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L180 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op y y))
def L394 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) x)
def L406 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) x)
def L1497 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op y (op z w)))
def L1758 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op x x) w))
def L1960 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op x z))
def L2194 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) y) (op w u))
def L2840 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w w)) u)
def L3001 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z y)) z) w)
def L4017 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op y w)) x)
def L4203 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z x) w) x)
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

theorem c4017_4203_prove : (∀ (A : Type) (op : A → A → A), L4017 A op → L4203 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v3) = (op v3 v0) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v3)) (Eq.symm (h v0 (op v0 v1) v2 v0)))) (Eq.symm (h v1 v3 v0 (op v0 (op v2 v0)))))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v0 v0 v1 v3)))) (derived1 v3 (op v1 v0) v0 v2))
  exact (Eq.symm (derived8 (op z x) w x y))
#print axioms c4017_4203_prove

theorem c44_4203_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4203 A op) := by
  intro A op h w x y z
  exact (Eq.symm (h (op (op z x) w) x y))
#print axioms c44_4203_prove

theorem c4017_406_prove : (∀ (A : Type) (op : A → A → A), L4017 A op → L406 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v3) = (op v3 v0) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v3)) (Eq.symm (h v0 (op v0 v1) v2 v0)))) (Eq.symm (h v1 v3 v0 (op v0 (op v2 v0)))))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v0 v0 v1 v3)))) (derived1 v3 (op v1 v0) v0 v2))
  exact (Eq.symm (derived8 z w x y))
#print axioms c4017_406_prove

theorem c4017_394_prove : (∀ (A : Type) (op : A → A → A), L4017 A op → L394 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v3) = (op v3 v0) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v3)) (Eq.symm (h v0 (op v0 v1) v2 v0)))) (Eq.symm (h v1 v3 v0 (op v0 (op v2 v0)))))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v0 v0 v1 v3)))) (derived1 v3 (op v1 v0) v0 v2))
  exact (Eq.symm (derived8 z x x y))
#print axioms c4017_394_prove

theorem c4017_180_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4017 A op → L180 A op) := by
  intro claim
  exact (by unfold L180; decide : ¬ L180 Bool m0) (claim Bool m0 (by unfold L4017; decide))
#print axioms c4017_180_disprove

theorem c406_4203_prove : (∀ (A : Type) (op : A → A → A), L406 A op → L4203 A op) := by
  intro A op h w x y z
  exact (h w x y (op z x))
#print axioms c406_4203_prove

theorem c4017_3001_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4017 A op → L3001 A op) := by
  intro claim
  exact (by unfold L3001; decide : ¬ L3001 Bool m0) (claim Bool m0 (by unfold L4017; decide))
#print axioms c4017_3001_disprove

theorem c4017_1960_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4017 A op → L1960 A op) := by
  intro claim
  exact (by unfold L1960; decide : ¬ L1960 Bool m0) (claim Bool m0 (by unfold L4017; decide))
#print axioms c4017_1960_disprove

theorem c394_4203_prove : (∀ (A : Type) (op : A → A → A), L394 A op → L4203 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (derived1 v0 v2 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived7 (op z x) w x y))
#print axioms c394_4203_prove

theorem c4017_2194_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4017 A op → L2194 A op) := by
  intro claim
  exact (by unfold L2194; decide : ¬ L2194 Bool m0) (claim Bool m0 (by unfold L4017; decide))
#print axioms c4017_2194_disprove

theorem c4017_1497_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4017 A op → L1497 A op) := by
  intro claim
  exact (by unfold L1497; decide : ¬ L1497 Bool m0) (claim Bool m0 (by unfold L4017; decide))
#print axioms c4017_1497_disprove

theorem c4017_1758_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4017 A op → L1758 A op) := by
  intro claim
  exact (by unfold L1758; decide : ¬ L1758 Bool m0) (claim Bool m0 (by unfold L4017; decide))
#print axioms c4017_1758_disprove

theorem c4017_2840_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4017 A op → L2840 A op) := by
  intro claim
  exact (by unfold L2840; decide : ¬ L2840 Bool m0) (claim Bool m0 (by unfold L4017; decide))
#print axioms c4017_2840_disprove
