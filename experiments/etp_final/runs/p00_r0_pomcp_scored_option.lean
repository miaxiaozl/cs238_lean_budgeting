import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L894 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op y y)))
def L1068 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y (op z w)) y))
def L2603 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) x)) z)
def L2639 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) u)) y)
def L3253 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x (op x x)))
def L3258 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y (op x x)))
def L4065 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op (op (op x x) x) x)
def L4155 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op y x) x) y)
def L4307 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op z (op z y))
def L4517 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op x z) w)
def L4636 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x y) x) = (op (op y x) y)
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

theorem c4155_1068_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4155 A op → L1068 A op) := by
  intro claim
  exact (by unfold L1068; decide : ¬ L1068 Bool m0) (claim Bool m0 (by unfold L4155; decide))
#print axioms c4155_1068_disprove

theorem c4155_4065_prove : (∀ (A : Type) (op : A → A → A), L4155 A op → L4065 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c4155_4065_prove

theorem c4155_2639_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4155 A op → L2639 A op) := by
  intro claim
  exact (by unfold L2639; decide : ¬ L2639 Bool m0) (claim Bool m0 (by unfold L4155; decide))
#print axioms c4155_2639_disprove

theorem c4155_4307_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4155 A op → L4307 A op) := by
  intro claim
  exact (by unfold L4307; decide : ¬ L4307 Bool m2) (claim Bool m2 (by unfold L4155; decide))
#print axioms c4155_4307_disprove

theorem c4155_3258_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4155 A op → L3258 A op) := by
  intro claim
  exact (by unfold L3258; decide : ¬ L3258 Bool m8) (claim Bool m8 (by unfold L4155; decide))
#print axioms c4155_3258_disprove

theorem c4155_894_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4155 A op → L894 A op) := by
  intro claim
  exact (by unfold L894; decide : ¬ L894 Bool m0) (claim Bool m0 (by unfold L4155; decide))
#print axioms c4155_894_disprove

theorem c4155_2603_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4155 A op → L2603 A op) := by
  intro claim
  exact (by unfold L2603; decide : ¬ L2603 Bool m0) (claim Bool m0 (by unfold L4155; decide))
#print axioms c4155_2603_disprove

theorem c4155_4636_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4155 A op → L4636 A op) := by
  intro claim
  exact (by unfold L4636; decide : ¬ L4636 Bool m2) (claim Bool m2 (by unfold L4155; decide))
#print axioms c4155_4636_disprove

theorem c4155_4517_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4155 A op → L4517 A op) := by
  intro claim
  exact (by unfold L4517; decide : ¬ L4517 Bool m2) (claim Bool m2 (by unfold L4155; decide))
#print axioms c4155_4517_disprove
