import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L77 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op y z)))
def L103 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) z))
def L1237 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op x y) z) w))
def L1338 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) y) z))
def L1557 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x (op y y)))
def L1792 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op z x) w))
def L1821 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w w) x))
def L3024 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) x) x)
def L3226 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) z) w) u)
def L4113 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op y z) w) y)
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

theorem c1237_1821_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1237 A op → L1821 A op) := by
  intro claim
  exact (by unfold L1821; decide : ¬ L1821 Bool m12) (claim Bool m12 (by unfold L1237; decide))
#print axioms c1237_1821_disprove

theorem c1237_103_prove : (∀ (A : Type) (op : A → A → A), L1237 A op → L103 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op (op v0 v1) v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 (op (op v0 v1) v2) v0 v0)))) (Eq.symm (h (op (op (op (op (op v0 v1) v2) v0) v0) v0) v0 v1 v2)))
  exact (Eq.symm (derived1 x y z))
#print axioms c1237_103_prove

theorem c1237_3024_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1237 A op → L3024 A op) := by
  intro claim
  exact (by unfold L3024; decide : ¬ L3024 Bool m12) (claim Bool m12 (by unfold L1237; decide))
#print axioms c1237_3024_disprove

theorem c1237_1338_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1237 A op → L1338 A op) := by
  intro claim
  exact (by unfold L1338; decide : ¬ L1338 Bool m12) (claim Bool m12 (by unfold L1237; decide))
#print axioms c1237_1338_disprove

theorem c1237_4113_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1237 A op → L4113 A op) := by
  intro claim
  exact (by unfold L4113; decide : ¬ L4113 Bool m12) (claim Bool m12 (by unfold L1237; decide))
#print axioms c1237_4113_disprove

theorem c1237_3226_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1237 A op → L3226 A op) := by
  intro claim
  exact (by unfold L3226; decide : ¬ L3226 Bool m12) (claim Bool m12 (by unfold L1237; decide))
#print axioms c1237_3226_disprove

theorem c1237_77_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1237 A op → L77 A op) := by
  intro claim
  exact (by unfold L77; decide : ¬ L77 Bool m12) (claim Bool m12 (by unfold L1237; decide))
#print axioms c1237_77_disprove

theorem c1237_1792_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1237 A op → L1792 A op) := by
  intro claim
  exact (by unfold L1792; decide : ¬ L1792 Bool m12) (claim Bool m12 (by unfold L1237; decide))
#print axioms c1237_1792_disprove

theorem c1237_1557_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1237 A op → L1557 A op) := by
  intro claim
  exact (by unfold L1557; decide : ¬ L1557 Bool m12) (claim Bool m12 (by unfold L1237; decide))
#print axioms c1237_1557_disprove
