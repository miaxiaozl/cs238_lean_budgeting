import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L223 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x y)) z)
def L1771 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op x w) u))
def L2680 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z x)) y)
def L2946 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op y y)) x) x)
def L2955 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y y)) z) w)
def L3068 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x y) x) y) x)
def L3683 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y x) (op z w))
def L4076 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op x y) z) x)
def L4374 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op w (op y z))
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

theorem c3068_4374_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3068 A op → L4374 A op) := by
  intro claim
  exact (by unfold L4374; decide : ¬ L4374 Bool m2) (claim Bool m2 (by unfold L3068; decide))
#print axioms c3068_4374_disprove

theorem c3068_1771_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3068 A op → L1771 A op) := by
  intro claim
  exact (by unfold L1771; decide : ¬ L1771 Bool m2) (claim Bool m2 (by unfold L3068; decide))
#print axioms c3068_1771_disprove

theorem c3068_2680_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3068 A op → L2680 A op) := by
  intro claim
  exact (by unfold L2680; decide : ¬ L2680 Bool m2) (claim Bool m2 (by unfold L3068; decide))
#print axioms c3068_2680_disprove

theorem c3068_2946_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3068 A op → L2946 A op) := by
  intro claim
  exact (by unfold L2946; decide : ¬ L2946 Bool m2) (claim Bool m2 (by unfold L3068; decide))
#print axioms c3068_2946_disprove

theorem c3068_4076_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3068 A op → L4076 A op) := by
  intro claim
  exact (by unfold L4076; decide : ¬ L4076 Bool m2) (claim Bool m2 (by unfold L3068; decide))
#print axioms c3068_4076_disprove

theorem c3068_223_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3068 A op → L223 A op) := by
  intro claim
  exact (by unfold L223; decide : ¬ L223 Bool m2) (claim Bool m2 (by unfold L3068; decide))
#print axioms c3068_223_disprove

theorem c3068_3683_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3068 A op → L3683 A op) := by
  intro claim
  exact (by unfold L3683; decide : ¬ L3683 Bool m2) (claim Bool m2 (by unfold L3068; decide))
#print axioms c3068_3683_disprove

theorem c3068_2955_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3068 A op → L2955 A op) := by
  intro claim
  exact (by unfold L2955; decide : ¬ L2955 Bool m2) (claim Bool m2 (by unfold L3068; decide))
#print axioms c3068_2955_disprove
