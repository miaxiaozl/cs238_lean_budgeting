import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L40 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y y)
def L1308 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op x z) w) y))
def L1342 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) z) z))
def L1539 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z (op y x)))
def L2513 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) x)) x)
def L2578 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z x) z)) w)
def L3520 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op y x) z))
def L3641 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w y) w))
def L3660 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x x) (op x y))
def L3704 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) (op z z))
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

theorem c3704_40_prove : (∀ (A : Type) (op : A → A → A), L3704 A op → L40 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v0) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0))) (Eq.symm (h v1 v0 v0)))
  exact (derived1 x y)
#print axioms c3704_40_prove

theorem c3704_2513_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3704 A op → L2513 A op) := by
  intro claim
  exact (by unfold L2513; decide : ¬ L2513 Bool m0) (claim Bool m0 (by unfold L3704; decide))
#print axioms c3704_2513_disprove

theorem c3704_1539_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3704 A op → L1539 A op) := by
  intro claim
  exact (by unfold L1539; decide : ¬ L1539 Bool m0) (claim Bool m0 (by unfold L3704; decide))
#print axioms c3704_1539_disprove

theorem c3704_1342_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3704 A op → L1342 A op) := by
  intro claim
  exact (by unfold L1342; decide : ¬ L1342 Bool m0) (claim Bool m0 (by unfold L3704; decide))
#print axioms c3704_1342_disprove

theorem c3704_1308_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3704 A op → L1308 A op) := by
  intro claim
  exact (by unfold L1308; decide : ¬ L1308 Bool m0) (claim Bool m0 (by unfold L3704; decide))
#print axioms c3704_1308_disprove

theorem c3704_3660_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3704 A op → L3660 A op) := by
  intro claim
  exact (by unfold L3660; decide : ¬ L3660 Bool m2) (claim Bool m2 (by unfold L3704; decide))
#print axioms c3704_3660_disprove

theorem c3704_2578_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3704 A op → L2578 A op) := by
  intro claim
  exact (by unfold L2578; decide : ¬ L2578 Bool m0) (claim Bool m0 (by unfold L3704; decide))
#print axioms c3704_2578_disprove

theorem c3704_3641_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3704 A op → L3641 A op) := by
  intro claim
  exact (by unfold L3641; decide : ¬ L3641 Bool m2) (claim Bool m2 (by unfold L3704; decide))
#print axioms c3704_3641_disprove

theorem c3704_3520_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3704 A op → L3520 A op) := by
  intro claim
  exact (by unfold L3520; decide : ¬ L3520 Bool m2) (claim Bool m2 (by unfold L3704; decide))
#print axioms c3704_3520_disprove
