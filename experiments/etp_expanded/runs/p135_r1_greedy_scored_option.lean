import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L606 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op w w))))
def L710 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op x z) y)))
def L1767 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op x w) x))
def L1898 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x y)) (op y y))
def L2583 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z x) w)) u)
def L3042 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) w) w)
def L3202 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) y) z) y)
def L4007 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y x)) z)
def L4241 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z z) w) u)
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

theorem c4007_4241_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4007 A op → L4241 A op) := by
  intro claim
  exact (by unfold L4241; decide : ¬ L4241 Bool m6) (claim Bool m6 (by unfold L4007; decide))
#print axioms c4007_4241_disprove

theorem c4007_710_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4007 A op → L710 A op) := by
  intro claim
  exact (by unfold L710; decide : ¬ L710 Bool m0) (claim Bool m0 (by unfold L4007; decide))
#print axioms c4007_710_disprove

theorem c4007_1898_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4007 A op → L1898 A op) := by
  intro claim
  exact (by unfold L1898; decide : ¬ L1898 Bool m0) (claim Bool m0 (by unfold L4007; decide))
#print axioms c4007_1898_disprove

theorem c4007_2583_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4007 A op → L2583 A op) := by
  intro claim
  exact (by unfold L2583; decide : ¬ L2583 Bool m0) (claim Bool m0 (by unfold L4007; decide))
#print axioms c4007_2583_disprove

theorem c4007_1767_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4007 A op → L1767 A op) := by
  intro claim
  exact (by unfold L1767; decide : ¬ L1767 Bool m0) (claim Bool m0 (by unfold L4007; decide))
#print axioms c4007_1767_disprove

theorem c4007_3202_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4007 A op → L3202 A op) := by
  intro claim
  exact (by unfold L3202; decide : ¬ L3202 Bool m0) (claim Bool m0 (by unfold L4007; decide))
#print axioms c4007_3202_disprove

theorem c4007_3042_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4007 A op → L3042 A op) := by
  intro claim
  exact (by unfold L3042; decide : ¬ L3042 Bool m0) (claim Bool m0 (by unfold L4007; decide))
#print axioms c4007_3042_disprove

theorem c4007_606_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4007 A op → L606 A op) := by
  intro claim
  exact (by unfold L606; decide : ¬ L606 Bool m0) (claim Bool m0 (by unfold L4007; decide))
#print axioms c4007_606_disprove
