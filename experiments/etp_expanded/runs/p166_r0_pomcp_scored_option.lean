import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L627 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op (op y z) z)))
def L809 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w w) w)))
def L870 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x x) (op x y)))
def L2070 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) (op x x))
def L2217 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op y x))
def L2678 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op y z)) w)
def L2790 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op y x)) w)
def L3388 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x (op z y)))
def L4140 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op x z) x) w)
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

theorem c2070_2678_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2070 A op → L2678 A op) := by
  intro claim
  exact (by unfold L2678; decide : ¬ L2678 Bool m5) (claim Bool m5 (by unfold L2070; decide))
#print axioms c2070_2678_disprove

theorem c2070_2217_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2070 A op → L2217 A op) := by
  intro claim
  exact (by unfold L2217; decide : ¬ L2217 Bool m12) (claim Bool m12 (by unfold L2070; decide))
#print axioms c2070_2217_disprove

theorem c2070_3388_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2070 A op → L3388 A op) := by
  intro claim
  exact (by unfold L3388; decide : ¬ L3388 Bool m12) (claim Bool m12 (by unfold L2070; decide))
#print axioms c2070_3388_disprove

theorem c2070_809_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2070 A op → L809 A op) := by
  intro claim
  exact (by unfold L809; decide : ¬ L809 Bool m5) (claim Bool m5 (by unfold L2070; decide))
#print axioms c2070_809_disprove

theorem c2070_870_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2070 A op → L870 A op) := by
  intro claim
  exact (by unfold L870; decide : ¬ L870 Bool m5) (claim Bool m5 (by unfold L2070; decide))
#print axioms c2070_870_disprove

theorem c2070_627_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2070 A op → L627 A op) := by
  intro claim
  exact (by unfold L627; decide : ¬ L627 Bool m5) (claim Bool m5 (by unfold L2070; decide))
#print axioms c2070_627_disprove

theorem c2070_2790_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2070 A op → L2790 A op) := by
  intro claim
  exact (by unfold L2790; decide : ¬ L2790 Bool m5) (claim Bool m5 (by unfold L2070; decide))
#print axioms c2070_2790_disprove

theorem c2070_4140_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2070 A op → L4140 A op) := by
  intro claim
  exact (by unfold L4140; decide : ¬ L4140 Bool m5) (claim Bool m5 (by unfold L2070; decide))
#print axioms c2070_4140_disprove
