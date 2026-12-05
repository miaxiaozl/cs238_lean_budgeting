import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L403 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) y)
def L407 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) y)
def L567 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y (op w y))))
def L589 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op x y))))
def L892 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x z) (op x w)))
def L1332 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) x) x))
def L2580 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z x) w)) y)
def L3049 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op (op y (op z w)) u) v)
def L3794 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op z y))
def L3901 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z y)) x)
def L4050 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w z)) y)
def L4524 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op y x) y)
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

theorem c1332_567_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1332 A op → L567 A op) := by
  intro claim
  exact (by unfold L567; decide : ¬ L567 Bool m5) (claim Bool m5 (by unfold L1332; decide))
#print axioms c1332_567_disprove

theorem c403_4050_prove : (∀ (A : Type) (op : A → A → A), L403 A op → L4050 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op z (op w z)))
#print axioms c403_4050_prove

theorem c1332_589_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1332 A op → L589 A op) := by
  intro claim
  exact (by unfold L589; decide : ¬ L589 Bool m5) (claim Bool m5 (by unfold L1332; decide))
#print axioms c1332_589_disprove

theorem c1332_892_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1332 A op → L892 A op) := by
  intro claim
  exact (by unfold L892; decide : ¬ L892 Bool m5) (claim Bool m5 (by unfold L1332; decide))
#print axioms c1332_892_disprove

theorem c407_4050_prove : (∀ (A : Type) (op : A → A → A), L407 A op → L4050 A op) := by
  intro A op h w x y z
  exact (h (op w z) x y z)
#print axioms c407_4050_prove

theorem c1332_3049_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1332 A op → L3049 A op) := by
  intro claim
  exact (by unfold L3049; decide : ¬ L3049 Bool m5) (claim Bool m5 (by unfold L1332; decide))
#print axioms c1332_3049_disprove

theorem c1332_2580_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1332 A op → L2580 A op) := by
  intro claim
  exact (by unfold L2580; decide : ¬ L2580 Bool m5) (claim Bool m5 (by unfold L1332; decide))
#print axioms c1332_2580_disprove

theorem c1332_3794_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1332 A op → L3794 A op) := by
  intro claim
  exact (by unfold L3794; decide : ¬ L3794 Bool m5) (claim Bool m5 (by unfold L1332; decide))
#print axioms c1332_3794_disprove

theorem c1332_4524_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1332 A op → L4524 A op) := by
  intro claim
  exact (by unfold L4524; decide : ¬ L4524 Bool m5) (claim Bool m5 (by unfold L1332; decide))
#print axioms c1332_4524_disprove
