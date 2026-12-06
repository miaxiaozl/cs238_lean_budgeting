import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L43 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y x)
def L333 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op x y))
def L377 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) x)
def L1012 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op w w)))
def L1036 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op x x)) y))
def L1048 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op y y)) x))
def L1183 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op z x)) w))
def L2649 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) (op y x)) x)
def L2904 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x x)) y) z)
def L3954 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op x y)) x)
def L4027 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op z y)) y)
def L4539 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op y w) u)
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

theorem c3954_1036_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3954 A op → L1036 A op) := by
  intro claim
  exact (by unfold L1036; decide : ¬ L1036 Bool m0) (claim Bool m0 (by unfold L3954; decide))
#print axioms c3954_1036_disprove

theorem c3954_1048_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3954 A op → L1048 A op) := by
  intro claim
  exact (by unfold L1048; decide : ¬ L1048 Bool m0) (claim Bool m0 (by unfold L3954; decide))
#print axioms c3954_1048_disprove

theorem c3954_4027_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3954 A op → L4027 A op) := by
  intro claim
  exact (by unfold L4027; decide : ¬ L4027 Bool m8) (claim Bool m8 (by unfold L3954; decide))
#print axioms c3954_4027_disprove

theorem c3954_4539_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3954 A op → L4539 A op) := by
  intro claim
  exact (by unfold L4539; decide : ¬ L4539 Bool m8) (claim Bool m8 (by unfold L3954; decide))
#print axioms c3954_4539_disprove

theorem c3954_1012_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3954 A op → L1012 A op) := by
  intro claim
  exact (by unfold L1012; decide : ¬ L1012 Bool m0) (claim Bool m0 (by unfold L3954; decide))
#print axioms c3954_1012_disprove

theorem c3954_2649_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3954 A op → L2649 A op) := by
  intro claim
  exact (by unfold L2649; decide : ¬ L2649 Bool m0) (claim Bool m0 (by unfold L3954; decide))
#print axioms c3954_2649_disprove

theorem c3954_2904_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3954 A op → L2904 A op) := by
  intro claim
  exact (by unfold L2904; decide : ¬ L2904 Bool m0) (claim Bool m0 (by unfold L3954; decide))
#print axioms c3954_2904_disprove

theorem c3954_1183_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3954 A op → L1183 A op) := by
  intro claim
  exact (by unfold L1183; decide : ¬ L1183 Bool m0) (claim Bool m0 (by unfold L3954; decide))
#print axioms c3954_1183_disprove
