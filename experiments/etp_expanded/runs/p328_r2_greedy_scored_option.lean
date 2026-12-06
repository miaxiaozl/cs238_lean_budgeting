import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L43 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y x)
def L750 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op x z) z)))
def L951 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) (op z x)))
def L1963 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op y y))
def L2259 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op x z))) x)
def L2268 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op y y))) z)
def L2366 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op x x))) z)
def L2914 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x y)) y) z)
def L3951 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op x x)) x)
def L3979 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z z)) x)
def L4656 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op x z) z)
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

theorem c3979_2259_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3979 A op → L2259 A op) := by
  intro claim
  exact (by unfold L2259; decide : ¬ L2259 Bool m0) (claim Bool m0 (by unfold L3979; decide))
#print axioms c3979_2259_disprove

theorem c3979_951_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3979 A op → L951 A op) := by
  intro claim
  exact (by unfold L951; decide : ¬ L951 Bool m0) (claim Bool m0 (by unfold L3979; decide))
#print axioms c3979_951_disprove

theorem c3979_2914_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3979 A op → L2914 A op) := by
  intro claim
  exact (by unfold L2914; decide : ¬ L2914 Bool m0) (claim Bool m0 (by unfold L3979; decide))
#print axioms c3979_2914_disprove

theorem c3979_1963_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3979 A op → L1963 A op) := by
  intro claim
  exact (by unfold L1963; decide : ¬ L1963 Bool m0) (claim Bool m0 (by unfold L3979; decide))
#print axioms c3979_1963_disprove

theorem c3979_2366_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3979 A op → L2366 A op) := by
  intro claim
  exact (by unfold L2366; decide : ¬ L2366 Bool m0) (claim Bool m0 (by unfold L3979; decide))
#print axioms c3979_2366_disprove

theorem c3979_2268_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3979 A op → L2268 A op) := by
  intro claim
  exact (by unfold L2268; decide : ¬ L2268 Bool m0) (claim Bool m0 (by unfold L3979; decide))
#print axioms c3979_2268_disprove

theorem c3979_750_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3979 A op → L750 A op) := by
  intro claim
  exact (by unfold L750; decide : ¬ L750 Bool m0) (claim Bool m0 (by unfold L3979; decide))
#print axioms c3979_750_disprove

theorem c3979_3951_prove : (∀ (A : Type) (op : A → A → A), L3979 A op → L3951 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3979_3951_prove
