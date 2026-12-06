import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L108 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y y) y))
def L109 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y y) z))
def L692 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op z y) z)))
def L1252 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op y y) y) y))
def L1253 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y y) y) z))
def L1457 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op y (op z x)))
def L2625 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) y)) z)
def L2703 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op x z)) y)
def L2767 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op z w)) z)
def L3156 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) y) z) y)
def L3572 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op (op z y) w))
def L3574 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z z) y))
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

theorem c1253_692_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1253 A op → L692 A op) := by
  intro claim
  exact (by unfold L692; decide : ¬ L692 Bool m4) (claim Bool m4 (by unfold L1253; decide))
#print axioms c1253_692_disprove

theorem c1253_3574_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1253 A op → L3574 A op) := by
  intro claim
  exact (by unfold L3574; decide : ¬ L3574 Bool m4) (claim Bool m4 (by unfold L1253; decide))
#print axioms c1253_3574_disprove

theorem c1253_1252_prove : (∀ (A : Type) (op : A → A → A), L1253 A op → L1252 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c1253_1252_prove

theorem c1253_2625_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1253 A op → L2625 A op) := by
  intro claim
  exact (by unfold L2625; decide : ¬ L2625 Bool m4) (claim Bool m4 (by unfold L1253; decide))
#print axioms c1253_2625_disprove

theorem c1253_108_prove : (∀ (A : Type) (op : A → A → A), L1253 A op → L108 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op (op v1 v1) v1)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h (op (op v1 v1) v1) v0 v0)))) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c1253_108_prove

theorem c1253_3156_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1253 A op → L3156 A op) := by
  intro claim
  exact (by unfold L3156; decide : ¬ L3156 Bool m4) (claim Bool m4 (by unfold L1253; decide))
#print axioms c1253_3156_disprove

theorem c1253_2767_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1253 A op → L2767 A op) := by
  intro claim
  exact (by unfold L2767; decide : ¬ L2767 Bool m4) (claim Bool m4 (by unfold L1253; decide))
#print axioms c1253_2767_disprove

theorem c1253_3572_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1253 A op → L3572 A op) := by
  intro claim
  exact (by unfold L3572; decide : ¬ L3572 Bool m4) (claim Bool m4 (by unfold L1253; decide))
#print axioms c1253_3572_disprove

theorem c1253_1457_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1253 A op → L1457 A op) := by
  intro claim
  exact (by unfold L1457; decide : ¬ L1457 Bool m4) (claim Bool m4 (by unfold L1253; decide))
#print axioms c1253_1457_disprove

theorem c1253_2703_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1253 A op → L2703 A op) := by
  intro claim
  exact (by unfold L2703; decide : ¬ L2703 Bool m4) (claim Bool m4 (by unfold L1253; decide))
#print axioms c1253_2703_disprove
