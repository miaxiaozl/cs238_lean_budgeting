import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L16 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y x))
def L26 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) y)
def L29 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) y)
def L274 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) y) y)
def L893 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op y x)))
def L1262 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) y) x))
def L1392 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z z) z) y))
def L2541 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op y y) x)) y)
def L3107 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) x) y) z)
def L4000 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op x w)) x)
def L4091 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op y y) x) y)
def L4130 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op x y) y) x)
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

theorem c2541_1392_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2541 A op → L1392 A op) := by
  intro claim
  exact (by unfold L1392; decide : ¬ L1392 Bool m6) (claim Bool m6 (by unfold L2541; decide))
#print axioms c2541_1392_disprove

theorem c2541_4130_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2541 A op → L4130 A op) := by
  intro claim
  exact (by unfold L4130; decide : ¬ L4130 Bool m6) (claim Bool m6 (by unfold L2541; decide))
#print axioms c2541_4130_disprove

theorem c2541_274_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2541 A op → L274 A op) := by
  intro claim
  exact (by unfold L274; decide : ¬ L274 Bool m6) (claim Bool m6 (by unfold L2541; decide))
#print axioms c2541_274_disprove

theorem c2541_1262_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2541 A op → L1262 A op) := by
  intro claim
  exact (by unfold L1262; decide : ¬ L1262 Bool m6) (claim Bool m6 (by unfold L2541; decide))
#print axioms c2541_1262_disprove

theorem c2541_4091_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2541 A op → L4091 A op) := by
  intro claim
  exact (by unfold L4091; decide : ¬ L4091 Bool m6) (claim Bool m6 (by unfold L2541; decide))
#print axioms c2541_4091_disprove

theorem c2541_893_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2541 A op → L893 A op) := by
  intro claim
  exact (by unfold L893; decide : ¬ L893 Bool m6) (claim Bool m6 (by unfold L2541; decide))
#print axioms c2541_893_disprove

theorem c2541_3107_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2541 A op → L3107 A op) := by
  intro claim
  exact (by unfold L3107; decide : ¬ L3107 Bool m6) (claim Bool m6 (by unfold L2541; decide))
#print axioms c2541_3107_disprove

theorem c2541_4000_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2541 A op → L4000 A op) := by
  intro claim
  exact (by unfold L4000; decide : ¬ L4000 Bool m6) (claim Bool m6 (by unfold L2541; decide))
#print axioms c2541_4000_disprove
