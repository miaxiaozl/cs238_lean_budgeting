import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L321 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op z w))
def L876 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x x) (op z y)))
def L2452 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op x y) z)) x)
def L2612 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z z) z)) w)
def L2951 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y y)) y) z)
def L3181 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) x) y) y)
def L3774 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op y z))
def L4068 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) y)
def L4070 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x y) x) x)
def L4078 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op x y) z) z)
def L4624 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) y) = (op (op z w) x)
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

theorem c4078_3181_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4078 A op → L3181 A op) := by
  intro claim
  exact (by unfold L3181; decide : ¬ L3181 Bool m0) (claim Bool m0 (by unfold L4078; decide))
#print axioms c4078_3181_disprove

theorem c4078_4070_prove : (∀ (A : Type) (op : A → A → A), L4078 A op → L4070 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c4078_4070_prove

theorem c4078_2612_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4078 A op → L2612 A op) := by
  intro claim
  exact (by unfold L2612; decide : ¬ L2612 Bool m0) (claim Bool m0 (by unfold L4078; decide))
#print axioms c4078_2612_disprove

theorem c4078_4068_prove : (∀ (A : Type) (op : A → A → A), L4078 A op → L4068 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c4078_4068_prove

theorem c4078_2951_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4078 A op → L2951 A op) := by
  intro claim
  exact (by unfold L2951; decide : ¬ L2951 Bool m0) (claim Bool m0 (by unfold L4078; decide))
#print axioms c4078_2951_disprove

theorem c4078_876_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4078 A op → L876 A op) := by
  intro claim
  exact (by unfold L876; decide : ¬ L876 Bool m0) (claim Bool m0 (by unfold L4078; decide))
#print axioms c4078_876_disprove

theorem c4078_2452_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4078 A op → L2452 A op) := by
  intro claim
  exact (by unfold L2452; decide : ¬ L2452 Bool m0) (claim Bool m0 (by unfold L4078; decide))
#print axioms c4078_2452_disprove

theorem c4078_3774_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4078 A op → L3774 A op) := by
  intro claim
  exact (by unfold L3774; decide : ¬ L3774 Bool m3) (claim Bool m3 (by unfold L4078; decide))
#print axioms c4078_3774_disprove

theorem c4078_4624_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4078 A op → L4624 A op) := by
  intro claim
  exact (by unfold L4624; decide : ¬ L4624 Bool m3) (claim Bool m3 (by unfold L4078; decide))
#print axioms c4078_4624_disprove

theorem c4078_321_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4078 A op → L321 A op) := by
  intro claim
  exact (by unfold L321; decide : ¬ L321 Bool m3) (claim Bool m3 (by unfold L4078; decide))
#print axioms c4078_321_disprove
