import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L155 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y z))
def L161 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op y z))
def L1093 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op z x)) y))
def L1715 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z w) z))
def L1985 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op z z))
def L2045 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) y) (op y z))
def L2128 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) x) (op y y))
def L2576 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) z)) y)
def L2959 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y z)) x) w)
def L3045 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z w)) u) y)
def L4250 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) y) w)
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

theorem c2045_2128_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2045 A op → L2128 A op) := by
  intro claim
  exact (by unfold L2128; decide : ¬ L2128 Bool m12) (claim Bool m12 (by unfold L2045; decide))
#print axioms c2045_2128_disprove

theorem c2045_1715_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2045 A op → L1715 A op) := by
  intro claim
  exact (by unfold L1715; decide : ¬ L1715 Bool m12) (claim Bool m12 (by unfold L2045; decide))
#print axioms c2045_1715_disprove

theorem c2045_1985_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2045 A op → L1985 A op) := by
  intro claim
  exact (by unfold L1985; decide : ¬ L1985 Bool m12) (claim Bool m12 (by unfold L2045; decide))
#print axioms c2045_1985_disprove

theorem c2045_1093_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2045 A op → L1093 A op) := by
  intro claim
  exact (by unfold L1093; decide : ¬ L1093 Bool m12) (claim Bool m12 (by unfold L2045; decide))
#print axioms c2045_1093_disprove

theorem c2045_2576_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2045 A op → L2576 A op) := by
  intro claim
  exact (by unfold L2576; decide : ¬ L2576 Bool m12) (claim Bool m12 (by unfold L2045; decide))
#print axioms c2045_2576_disprove

theorem c2045_2959_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2045 A op → L2959 A op) := by
  intro claim
  exact (by unfold L2959; decide : ¬ L2959 Bool m12) (claim Bool m12 (by unfold L2045; decide))
#print axioms c2045_2959_disprove

theorem c2045_4250_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2045 A op → L4250 A op) := by
  intro claim
  exact (by unfold L4250; decide : ¬ L4250 Bool m12) (claim Bool m12 (by unfold L2045; decide))
#print axioms c2045_4250_disprove

theorem c2045_3045_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2045 A op → L3045 A op) := by
  intro claim
  exact (by unfold L3045; decide : ¬ L3045 Bool m12) (claim Bool m12 (by unfold L2045; decide))
#print axioms c2045_3045_disprove
