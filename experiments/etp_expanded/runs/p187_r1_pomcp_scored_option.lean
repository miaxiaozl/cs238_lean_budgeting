import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L877 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x x) (op z z)))
def L952 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) (op z y)))
def L1451 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op y (op x x)))
def L1514 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y x) (op z (op w u)))
def L1739 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op z x) y))
def L2022 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op z w))
def L2370 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op x y))) z)
def L2634 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) w)) y)
def L2837 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w w)) y)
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

theorem c1451_877_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1451 A op → L877 A op) := by
  intro claim
  exact (by unfold L877; decide : ¬ L877 Bool m3) (claim Bool m3 (by unfold L1451; decide))
#print axioms c1451_877_disprove

theorem c1451_1514_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1451 A op → L1514 A op) := by
  intro claim
  exact (by unfold L1514; decide : ¬ L1514 Bool m3) (claim Bool m3 (by unfold L1451; decide))
#print axioms c1451_1514_disprove

theorem c1451_2022_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1451 A op → L2022 A op) := by
  intro claim
  exact (by unfold L2022; decide : ¬ L2022 Bool m3) (claim Bool m3 (by unfold L1451; decide))
#print axioms c1451_2022_disprove

theorem c1451_2634_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1451 A op → L2634 A op) := by
  intro claim
  exact (by unfold L2634; decide : ¬ L2634 Bool m3) (claim Bool m3 (by unfold L1451; decide))
#print axioms c1451_2634_disprove

theorem c1451_1739_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1451 A op → L1739 A op) := by
  intro claim
  exact (by unfold L1739; decide : ¬ L1739 Bool m3) (claim Bool m3 (by unfold L1451; decide))
#print axioms c1451_1739_disprove

theorem c1451_952_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1451 A op → L952 A op) := by
  intro claim
  exact (by unfold L952; decide : ¬ L952 Bool m3) (claim Bool m3 (by unfold L1451; decide))
#print axioms c1451_952_disprove

theorem c1451_2837_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1451 A op → L2837 A op) := by
  intro claim
  exact (by unfold L2837; decide : ¬ L2837 Bool m3) (claim Bool m3 (by unfold L1451; decide))
#print axioms c1451_2837_disprove

theorem c1451_2370_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1451 A op → L2370 A op) := by
  intro claim
  exact (by unfold L2370; decide : ¬ L2370 Bool m3) (claim Bool m3 (by unfold L1451; decide))
#print axioms c1451_2370_disprove
