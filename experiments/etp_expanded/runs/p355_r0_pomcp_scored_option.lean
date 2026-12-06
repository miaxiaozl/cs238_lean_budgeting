import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L176 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op x x))
def L182 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z x))
def L368 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y y) y)
def L371 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) y)
def L639 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op (op y x) x)))
def L950 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z x) (op y w)))
def L1273 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y z) w) w))
def L1320 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y x) z) z))
def L2274 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op z x))) y)
def L2457 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y x) x)) y)
def L4067 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) x)
def L4097 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y y) z) y)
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

theorem c4097_368_prove : (∀ (A : Type) (op : A → A → A), L4097 A op → L368 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v0) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0))) (Eq.symm (h v1 v0 v0)))
  have derived6 : ∀ v0 v1 v2 : A, (op (op v0 v0) v1) = (op v2 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (derived1 (op v1 v1) v0))) (Eq.symm (h v2 v1 (op v1 v1))))
  exact (Eq.symm (derived6 y y x))
#print axioms c4097_368_prove

theorem c4097_4067_prove : (∀ (A : Type) (op : A → A → A), L4097 A op → L4067 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c4097_4067_prove

theorem c4097_639_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4097 A op → L639 A op) := by
  intro claim
  exact (by unfold L639; decide : ¬ L639 Bool m0) (claim Bool m0 (by unfold L4097; decide))
#print axioms c4097_639_disprove

theorem c4097_182_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4097 A op → L182 A op) := by
  intro claim
  exact (by unfold L182; decide : ¬ L182 Bool m0) (claim Bool m0 (by unfold L4097; decide))
#print axioms c4097_182_disprove

theorem c4097_176_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4097 A op → L176 A op) := by
  intro claim
  exact (by unfold L176; decide : ¬ L176 Bool m0) (claim Bool m0 (by unfold L4097; decide))
#print axioms c4097_176_disprove

theorem c4097_1273_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4097 A op → L1273 A op) := by
  intro claim
  exact (by unfold L1273; decide : ¬ L1273 Bool m0) (claim Bool m0 (by unfold L4097; decide))
#print axioms c4097_1273_disprove

theorem c4097_2457_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4097 A op → L2457 A op) := by
  intro claim
  exact (by unfold L2457; decide : ¬ L2457 Bool m0) (claim Bool m0 (by unfold L4097; decide))
#print axioms c4097_2457_disprove

theorem c4097_1320_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4097 A op → L1320 A op) := by
  intro claim
  exact (by unfold L1320; decide : ¬ L1320 Bool m0) (claim Bool m0 (by unfold L4097; decide))
#print axioms c4097_1320_disprove

theorem c4097_950_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4097 A op → L950 A op) := by
  intro claim
  exact (by unfold L950; decide : ¬ L950 Bool m0) (claim Bool m0 (by unfold L4097; decide))
#print axioms c4097_950_disprove

theorem c4097_2274_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4097 A op → L2274 A op) := by
  intro claim
  exact (by unfold L2274; decide : ¬ L2274 Bool m0) (claim Bool m0 (by unfold L4097; decide))
#print axioms c4097_2274_disprove
