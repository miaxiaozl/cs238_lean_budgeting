import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L510 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op y (op x x))))
def L570 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op y (op w u))))
def L839 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y x) (op z y)))
def L1548 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op z (op w y)))
def L2035 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op (op x x) x) (op x x))
def L2053 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) x) (op y x))
def L2350 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op z x))) w)
def L2674 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op y y)) z)
def L3768 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op x x))
def L4436 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op (op x y) y)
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

theorem c2053_2035_prove : (∀ (A : Type) (op : A → A → A), L2053 A op → L2035 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c2053_2035_prove

theorem c2053_570_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2053 A op → L570 A op) := by
  intro claim
  exact (by unfold L570; decide : ¬ L570 Bool m1) (claim Bool m1 (by unfold L2053; decide))
#print axioms c2053_570_disprove

theorem c2053_839_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2053 A op → L839 A op) := by
  intro claim
  exact (by unfold L839; decide : ¬ L839 Bool m1) (claim Bool m1 (by unfold L2053; decide))
#print axioms c2053_839_disprove

theorem c2053_2350_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2053 A op → L2350 A op) := by
  intro claim
  exact (by unfold L2350; decide : ¬ L2350 Bool m1) (claim Bool m1 (by unfold L2053; decide))
#print axioms c2053_2350_disprove

theorem c2053_1548_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2053 A op → L1548 A op) := by
  intro claim
  exact (by unfold L1548; decide : ¬ L1548 Bool m1) (claim Bool m1 (by unfold L2053; decide))
#print axioms c2053_1548_disprove

theorem c2053_2674_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2053 A op → L2674 A op) := by
  intro claim
  exact (by unfold L2674; decide : ¬ L2674 Bool m1) (claim Bool m1 (by unfold L2053; decide))
#print axioms c2053_2674_disprove

theorem c2053_3768_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2053 A op → L3768 A op) := by
  intro claim
  exact (by unfold L3768; decide : ¬ L3768 Bool m1) (claim Bool m1 (by unfold L2053; decide))
#print axioms c2053_3768_disprove

theorem c2053_510_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2053 A op → L510 A op) := by
  intro claim
  exact (by unfold L510; decide : ¬ L510 Bool m1) (claim Bool m1 (by unfold L2053; decide))
#print axioms c2053_510_disprove

theorem c2053_4436_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2053 A op → L4436 A op) := by
  intro claim
  exact (by unfold L4436; decide : ¬ L4436 Bool m1) (claim Bool m1 (by unfold L2053; decide))
#print axioms c2053_4436_disprove
