import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L124 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y x) x))
def L185 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op z w))
def L1381 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z y) w) w))
def L1681 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op (op x x) x))
def L1789 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z x) x))
def L1818 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w z) z))
def L1884 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x x)) (op x x))
def L1885 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x x)) (op x y))
def L2002 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op z z))
def L2736 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op x y)) x)
def L3637 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op w x) u))
def L4114 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op y z) w) z)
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

theorem c1789_1681_prove : (∀ (A : Type) (op : A → A → A), L1789 A op → L1681 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c1789_1681_prove

theorem c1789_2736_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1789 A op → L2736 A op) := by
  intro claim
  exact (by unfold L2736; decide : ¬ L2736 Bool m5) (claim Bool m5 (by unfold L1789; decide))
#print axioms c1789_2736_disprove

theorem c1789_185_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1789 A op → L185 A op) := by
  intro claim
  exact (by unfold L185; decide : ¬ L185 Bool m5) (claim Bool m5 (by unfold L1789; decide))
#print axioms c1789_185_disprove

theorem c1789_1885_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1789 A op → L1885 A op) := by
  intro claim
  exact (by unfold L1885; decide : ¬ L1885 Bool m5) (claim Bool m5 (by unfold L1789; decide))
#print axioms c1789_1885_disprove

theorem c1789_4114_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1789 A op → L4114 A op) := by
  intro claim
  exact (by unfold L4114; decide : ¬ L4114 Bool m5) (claim Bool m5 (by unfold L1789; decide))
#print axioms c1789_4114_disprove

theorem c1789_1818_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1789 A op → L1818 A op) := by
  intro claim
  exact (by unfold L1818; decide : ¬ L1818 Bool m5) (claim Bool m5 (by unfold L1789; decide))
#print axioms c1789_1818_disprove

theorem c1789_1381_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1789 A op → L1381 A op) := by
  intro claim
  exact (by unfold L1381; decide : ¬ L1381 Bool m5) (claim Bool m5 (by unfold L1789; decide))
#print axioms c1789_1381_disprove

theorem c1789_2002_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1789 A op → L2002 A op) := by
  intro claim
  exact (by unfold L2002; decide : ¬ L2002 Bool m5) (claim Bool m5 (by unfold L1789; decide))
#print axioms c1789_2002_disprove

theorem c1789_3637_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1789 A op → L3637 A op) := by
  intro claim
  exact (by unfold L3637; decide : ¬ L3637 Bool m5) (claim Bool m5 (by unfold L1789; decide))
#print axioms c1789_3637_disprove
