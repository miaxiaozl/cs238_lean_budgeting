import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L165 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op z w))
def L586 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op z (op w w))))
def L1663 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op y z) w))
def L1945 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op y x))
def L2049 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x x) y) (op z w))
def L2923 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x z)) y) x)
def L3084 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x y) y) z) w)
def L3562 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op y z) y))
def L3715 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x x) (op y y))
def L3718 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x x) (op z y))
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

theorem c3718_3715_prove : (∀ (A : Type) (op : A → A → A), L3718 A op → L3715 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c3718_3715_prove

theorem c3718_1945_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3718 A op → L1945 A op) := by
  intro claim
  exact (by unfold L1945; decide : ¬ L1945 Bool m0) (claim Bool m0 (by unfold L3718; decide))
#print axioms c3718_1945_disprove

theorem c3718_2923_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3718 A op → L2923 A op) := by
  intro claim
  exact (by unfold L2923; decide : ¬ L2923 Bool m0) (claim Bool m0 (by unfold L3718; decide))
#print axioms c3718_2923_disprove

theorem c3718_586_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3718 A op → L586 A op) := by
  intro claim
  exact (by unfold L586; decide : ¬ L586 Bool m0) (claim Bool m0 (by unfold L3718; decide))
#print axioms c3718_586_disprove

theorem c3718_2049_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3718 A op → L2049 A op) := by
  intro claim
  exact (by unfold L2049; decide : ¬ L2049 Bool m0) (claim Bool m0 (by unfold L3718; decide))
#print axioms c3718_2049_disprove

theorem c3718_165_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3718 A op → L165 A op) := by
  intro claim
  exact (by unfold L165; decide : ¬ L165 Bool m0) (claim Bool m0 (by unfold L3718; decide))
#print axioms c3718_165_disprove

theorem c3718_3084_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3718 A op → L3084 A op) := by
  intro claim
  exact (by unfold L3084; decide : ¬ L3084 Bool m0) (claim Bool m0 (by unfold L3718; decide))
#print axioms c3718_3084_disprove

theorem c3718_1663_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3718 A op → L1663 A op) := by
  intro claim
  exact (by unfold L1663; decide : ¬ L1663 Bool m0) (claim Bool m0 (by unfold L3718; decide))
#print axioms c3718_1663_disprove

theorem c3718_3562_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3718 A op → L3562 A op) := by
  intro claim
  exact (by unfold L3562; decide : ¬ L3562 Bool m12) (claim Bool m12 (by unfold L3718; decide))
#print axioms c3718_3562_disprove
