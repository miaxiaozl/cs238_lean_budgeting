import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L79 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z y)))
def L358 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w u))
def L410 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) u)
def L508 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op x (op z z))))
def L786 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op z w) x)))
def L1463 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z (op x z)))
def L2231 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op w u))
def L2851 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op x x)) y) z)
def L3366 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op y x)))
def L4061 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w u)) z)
def L4064 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, (op x y) = (op (op z (op w u)) v)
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

theorem c4064_358_prove : (∀ (A : Type) (op : A → A → A), L4064 A op → L358 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v0 v2 v3 v0)))
  exact (derived1 x y z (op w u))
#print axioms c4064_358_prove

theorem c4064_508_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4064 A op → L508 A op) := by
  intro claim
  exact (by unfold L508; decide : ¬ L508 Bool m0) (claim Bool m0 (by unfold L4064; decide))
#print axioms c4064_508_disprove

theorem c358_3366_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L3366 A op) := by
  intro A op h x y z
  exact (h (op y x) z x y y)
#print axioms c358_3366_prove

theorem c4064_3366_prove : (∀ (A : Type) (op : A → A → A), L4064 A op → L3366 A op) := fun A op h => c358_3366_prove A op (c4064_358_prove A op h)
#print axioms c4064_3366_prove

theorem c4064_410_prove : (∀ (A : Type) (op : A → A → A), L4064 A op → L410 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v0 v2 v3 v0)))
  exact (derived1 x y (op z w) u)
#print axioms c4064_410_prove

theorem c410_4061_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L4061 A op) := by
  intro A op h u w x y z
  exact (h z (op w u) x y z)
#print axioms c410_4061_prove

theorem c4064_4061_prove : (∀ (A : Type) (op : A → A → A), L4064 A op → L4061 A op) := fun A op h => c410_4061_prove A op (c4064_410_prove A op h)
#print axioms c4064_4061_prove

theorem c4064_41_prove : (∀ (A : Type) (op : A → A → A), L4064 A op → L41 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v0 v2 v3 v0)))
  exact (derived1 x x y z)
#print axioms c4064_41_prove

theorem c4064_786_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4064 A op → L786 A op) := by
  intro claim
  exact (by unfold L786; decide : ¬ L786 Bool m0) (claim Bool m0 (by unfold L4064; decide))
#print axioms c4064_786_disprove

theorem c358_4061_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L4061 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y (op z (op w u)) z)
#print axioms c358_4061_prove

theorem c4064_2851_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4064 A op → L2851 A op) := by
  intro claim
  exact (by unfold L2851; decide : ¬ L2851 Bool m0) (claim Bool m0 (by unfold L4064; decide))
#print axioms c4064_2851_disprove

theorem c41_3366_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3366 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y y (op z (op y x)))
#print axioms c41_3366_prove

theorem c410_3366_prove : (∀ (A : Type) (op : A → A → A), L410 A op → L3366 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y (op z (op y x)))
#print axioms c410_3366_prove

theorem c4064_2231_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4064 A op → L2231 A op) := by
  intro claim
  exact (by unfold L2231; decide : ¬ L2231 Bool m0) (claim Bool m0 (by unfold L4064; decide))
#print axioms c4064_2231_disprove

theorem c41_4061_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4061 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op z (op w u)) z)
#print axioms c41_4061_prove

theorem c4064_79_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4064 A op → L79 A op) := by
  intro claim
  exact (by unfold L79; decide : ¬ L79 Bool m0) (claim Bool m0 (by unfold L4064; decide))
#print axioms c4064_79_disprove

theorem c4064_1463_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4064 A op → L1463 A op) := by
  intro claim
  exact (by unfold L1463; decide : ¬ L1463 Bool m0) (claim Bool m0 (by unfold L4064; decide))
#print axioms c4064_1463_disprove
