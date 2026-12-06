import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L535 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op z (op w w))))
def L936 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) (op z z)))
def L1020 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op (op x (op x x)) x))
def L1026 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x (op y x)) y))
def L1162 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op x w)) u))
def L1195 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op z w)) w))
def L3175 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y y) z) w) u)
def L3253 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x (op x x)))
def L3319 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y (op y y)))
def L3377 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z (op w w)))
def L4068 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) y)
def L4135 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x y) z) z)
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

theorem c1026_1020_prove : (∀ (A : Type) (op : A → A → A), L1026 A op → L1020 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c1026_1020_prove

theorem c1026_3377_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1026 A op → L3377 A op) := by
  intro claim
  exact (by unfold L3377; decide : ¬ L3377 Bool m6) (claim Bool m6 (by unfold L1026; decide))
#print axioms c1026_3377_disprove

theorem c1026_936_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1026 A op → L936 A op) := by
  intro claim
  exact (by unfold L936; decide : ¬ L936 Bool m6) (claim Bool m6 (by unfold L1026; decide))
#print axioms c1026_936_disprove

theorem c1026_3175_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1026 A op → L3175 A op) := by
  intro claim
  exact (by unfold L3175; decide : ¬ L3175 Bool m6) (claim Bool m6 (by unfold L1026; decide))
#print axioms c1026_3175_disprove

theorem c1026_1162_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1026 A op → L1162 A op) := by
  intro claim
  exact (by unfold L1162; decide : ¬ L1162 Bool m6) (claim Bool m6 (by unfold L1026; decide))
#print axioms c1026_1162_disprove

theorem c1026_535_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1026 A op → L535 A op) := by
  intro claim
  exact (by unfold L535; decide : ¬ L535 Bool m6) (claim Bool m6 (by unfold L1026; decide))
#print axioms c1026_535_disprove

theorem c1026_1195_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1026 A op → L1195 A op) := by
  intro claim
  exact (by unfold L1195; decide : ¬ L1195 Bool m6) (claim Bool m6 (by unfold L1026; decide))
#print axioms c1026_1195_disprove
