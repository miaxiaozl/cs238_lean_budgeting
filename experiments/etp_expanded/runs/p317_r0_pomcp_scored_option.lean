import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L23 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) x)
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L214 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) x)
def L1443 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op x (op x z)))
def L1485 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op x (op z y)))
def L1935 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y y)) (op y y))
def L2247 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x (op y y))) y)
def L2306 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op y z))) x)
def L2516 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x z) x)) w)
def L2655 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) (op y z)) x)
def L3534 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op z y) z))
def L4491 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op z x) z)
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

theorem c2655_2306_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2655 A op → L2306 A op) := by
  intro claim
  exact (by unfold L2306; decide : ¬ L2306 Bool m12) (claim Bool m12 (by unfold L2655; decide))
#print axioms c2655_2306_disprove

theorem c2655_4491_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2655 A op → L4491 A op) := by
  intro claim
  exact (by unfold L4491; decide : ¬ L4491 Bool m10) (claim Bool m10 (by unfold L2655; decide))
#print axioms c2655_4491_disprove

theorem c2655_1935_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2655 A op → L1935 A op) := by
  intro claim
  exact (by unfold L1935; decide : ¬ L1935 Bool m10) (claim Bool m10 (by unfold L2655; decide))
#print axioms c2655_1935_disprove

theorem c2655_2516_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2655 A op → L2516 A op) := by
  intro claim
  exact (by unfold L2516; decide : ¬ L2516 Bool m10) (claim Bool m10 (by unfold L2655; decide))
#print axioms c2655_2516_disprove

theorem c2655_3534_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2655 A op → L3534 A op) := by
  intro claim
  exact (by unfold L3534; decide : ¬ L3534 Bool m10) (claim Bool m10 (by unfold L2655; decide))
#print axioms c2655_3534_disprove

theorem c2655_1443_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2655 A op → L1443 A op) := by
  intro claim
  exact (by unfold L1443; decide : ¬ L1443 Bool m10) (claim Bool m10 (by unfold L2655; decide))
#print axioms c2655_1443_disprove

theorem c2655_1485_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2655 A op → L1485 A op) := by
  intro claim
  exact (by unfold L1485; decide : ¬ L1485 Bool m10) (claim Bool m10 (by unfold L2655; decide))
#print axioms c2655_1485_disprove

theorem c2655_2247_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2655 A op → L2247 A op) := by
  intro claim
  exact (by unfold L2247; decide : ¬ L2247 Bool m10) (claim Bool m10 (by unfold L2655; decide))
#print axioms c2655_2247_disprove
