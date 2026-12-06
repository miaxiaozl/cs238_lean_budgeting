import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L352 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z z))
def L621 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op (op y x) z)))
def L1150 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x y)) x))
def L1544 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z (op z y)))
def L1943 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op x z))
def L2815 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op z z)) w)
def L2989 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z x)) w) u)
def L3709 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) (op w w))
def L3854 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op w w))
def L4463 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op (op z z) w)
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

theorem c4463_1150_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4463 A op → L1150 A op) := by
  intro claim
  exact (by unfold L1150; decide : ¬ L1150 Bool m0) (claim Bool m0 (by unfold L4463; decide))
#print axioms c4463_1150_disprove

theorem c4463_1544_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4463 A op → L1544 A op) := by
  intro claim
  exact (by unfold L1544; decide : ¬ L1544 Bool m0) (claim Bool m0 (by unfold L4463; decide))
#print axioms c4463_1544_disprove

theorem c4463_621_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4463 A op → L621 A op) := by
  intro claim
  exact (by unfold L621; decide : ¬ L621 Bool m0) (claim Bool m0 (by unfold L4463; decide))
#print axioms c4463_621_disprove

theorem c4463_2989_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4463 A op → L2989 A op) := by
  intro claim
  exact (by unfold L2989; decide : ¬ L2989 Bool m0) (claim Bool m0 (by unfold L4463; decide))
#print axioms c4463_2989_disprove

theorem c4463_1943_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4463 A op → L1943 A op) := by
  intro claim
  exact (by unfold L1943; decide : ¬ L1943 Bool m0) (claim Bool m0 (by unfold L4463; decide))
#print axioms c4463_1943_disprove

theorem c4463_2815_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4463 A op → L2815 A op) := by
  intro claim
  exact (by unfold L2815; decide : ¬ L2815 Bool m0) (claim Bool m0 (by unfold L4463; decide))
#print axioms c4463_2815_disprove

theorem c46_3709_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3709 A op) := by
  intro A op h w x y z
  exact (h (op w w) x x (op y z))
#print axioms c46_3709_prove

theorem c41_3854_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3854 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op z w) (op w w))
#print axioms c41_3854_prove

theorem c352_3854_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3854 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y (op z w) (op w w))
#print axioms c352_3854_prove

theorem c41_3709_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3709 A op) := by
  intro A op h w x y z
  exact (h x (op y z) (op w w))
#print axioms c41_3709_prove

theorem c46_3854_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3854 A op) := by
  intro A op h w x y z
  exact (h (op w w) x y (op z w))
#print axioms c46_3854_prove

theorem c352_3709_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3709 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x x (op y z) (op w w))
#print axioms c352_3709_prove
