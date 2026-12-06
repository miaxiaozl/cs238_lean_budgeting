import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L104 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) x))
def L110 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) x))
def L398 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) x)
def L496 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z (op w y))))
def L613 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op y (op z (op w (op u v))))
def L821 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x x) (op y z)))
def L1228 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op x y) x) x))
def L1258 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) x) x))
def L1877 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) (op z z))
def L2483 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y z) y)) w)
def L2759 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op z y)) z)
def L4486 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op y z) y)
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

theorem c821_4486_disprove : ¬ (∀ (A : Type) (op : A → A → A), L821 A op → L4486 A op) := by
  intro claim
  exact (by unfold L4486; decide : ¬ L4486 Bool m4) (claim Bool m4 (by unfold L821; decide))
#print axioms c821_4486_disprove

theorem c821_1877_disprove : ¬ (∀ (A : Type) (op : A → A → A), L821 A op → L1877 A op) := by
  intro claim
  exact (by unfold L1877; decide : ¬ L1877 Bool m4) (claim Bool m4 (by unfold L821; decide))
#print axioms c821_1877_disprove

theorem c821_398_disprove : ¬ (∀ (A : Type) (op : A → A → A), L821 A op → L398 A op) := by
  intro claim
  exact (by unfold L398; decide : ¬ L398 Bool m4) (claim Bool m4 (by unfold L821; decide))
#print axioms c821_398_disprove

theorem c821_613_disprove : ¬ (∀ (A : Type) (op : A → A → A), L821 A op → L613 A op) := by
  intro claim
  exact (by unfold L613; decide : ¬ L613 Bool m4) (claim Bool m4 (by unfold L821; decide))
#print axioms c821_613_disprove

theorem c821_2759_disprove : ¬ (∀ (A : Type) (op : A → A → A), L821 A op → L2759 A op) := by
  intro claim
  exact (by unfold L2759; decide : ¬ L2759 Bool m4) (claim Bool m4 (by unfold L821; decide))
#print axioms c821_2759_disprove

theorem c821_2483_disprove : ¬ (∀ (A : Type) (op : A → A → A), L821 A op → L2483 A op) := by
  intro claim
  exact (by unfold L2483; decide : ¬ L2483 Bool m4) (claim Bool m4 (by unfold L821; decide))
#print axioms c821_2483_disprove

theorem c821_496_disprove : ¬ (∀ (A : Type) (op : A → A → A), L821 A op → L496 A op) := by
  intro claim
  exact (by unfold L496; decide : ¬ L496 Bool m4) (claim Bool m4 (by unfold L821; decide))
#print axioms c821_496_disprove

theorem c104_1258_prove : (∀ (A : Type) (op : A → A → A), L104 A op → L1258 A op) := by
  intro A op h x y z
  exact (h x (op y z))
#print axioms c104_1258_prove

theorem c110_1258_prove : (∀ (A : Type) (op : A → A → A), L110 A op → L1258 A op) := by
  intro A op h x y z
  exact (h x (op y z) x)
#print axioms c110_1258_prove
