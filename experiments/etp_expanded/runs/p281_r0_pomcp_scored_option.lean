import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L38 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x y)
def L328 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z x))
def L380 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) x)
def L755 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op x w) w)))
def L851 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y y) (op z w)))
def L1278 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x x) y) x))
def L1636 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op (op y x) z))
def L2223 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op z y))
def L2381 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op y x))) x)
def L2592 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) z)) x)
def L3934 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z x)) x)
def L4550 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op z z) z)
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

theorem c3934_38_prove : (∀ (A : Type) (op : A → A → A), L3934 A op → L38 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x x y)
#print axioms c3934_38_prove

theorem c3934_328_prove : (∀ (A : Type) (op : A → A → A), L3934 A op → L328 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z x))
#print axioms c3934_328_prove

theorem c3934_380_prove : (∀ (A : Type) (op : A → A → A), L3934 A op → L380 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 : A, (op (op v0 v1) v0) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v0)) (derived1 v0 (op v0 v0) v1))) (Eq.symm (h v0 v2 v0)))
  exact (Eq.symm (derived6 x z y))
#print axioms c3934_380_prove

theorem c3934_1278_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3934 A op → L1278 A op) := by
  intro claim
  exact (by unfold L1278; decide : ¬ L1278 Bool m0) (claim Bool m0 (by unfold L3934; decide))
#print axioms c3934_1278_disprove

theorem c3934_2592_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3934 A op → L2592 A op) := by
  intro claim
  exact (by unfold L2592; decide : ¬ L2592 Bool m0) (claim Bool m0 (by unfold L3934; decide))
#print axioms c3934_2592_disprove

theorem c3934_851_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3934 A op → L851 A op) := by
  intro claim
  exact (by unfold L851; decide : ¬ L851 Bool m0) (claim Bool m0 (by unfold L3934; decide))
#print axioms c3934_851_disprove

theorem c3934_2223_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3934 A op → L2223 A op) := by
  intro claim
  exact (by unfold L2223; decide : ¬ L2223 Bool m0) (claim Bool m0 (by unfold L3934; decide))
#print axioms c3934_2223_disprove

theorem c3934_2381_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3934 A op → L2381 A op) := by
  intro claim
  exact (by unfold L2381; decide : ¬ L2381 Bool m0) (claim Bool m0 (by unfold L3934; decide))
#print axioms c3934_2381_disprove

theorem c3934_755_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3934 A op → L755 A op) := by
  intro claim
  exact (by unfold L755; decide : ¬ L755 Bool m0) (claim Bool m0 (by unfold L3934; decide))
#print axioms c3934_755_disprove

theorem c3934_4550_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3934 A op → L4550 A op) := by
  intro claim
  exact (by unfold L4550; decide : ¬ L4550 Bool m12) (claim Bool m12 (by unfold L3934; decide))
#print axioms c3934_4550_disprove

theorem c3934_1636_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3934 A op → L1636 A op) := by
  intro claim
  exact (by unfold L1636; decide : ¬ L1636 Bool m0) (claim Bool m0 (by unfold L3934; decide))
#print axioms c3934_1636_disprove
