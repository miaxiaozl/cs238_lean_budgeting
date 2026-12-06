import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L325 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y x))
def L505 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op x (op y z))))
def L1472 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op z (op z w)))
def L1811 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w y) x))
def L2398 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op z x))) x)
def L3188 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) x) w) x)
def L3221 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) z) z) w)
def L3925 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op y x)) y)
def L3926 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op y x)) z)
def L4105 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y z) y) y)
def L4334 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op z (op w x))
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

theorem c3926_505_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L505 A op) := by
  intro claim
  exact (by unfold L505; decide : ¬ L505 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_505_disprove

theorem c3926_1472_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L1472 A op) := by
  intro claim
  exact (by unfold L1472; decide : ¬ L1472 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_1472_disprove

theorem c3926_2398_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L2398 A op) := by
  intro claim
  exact (by unfold L2398; decide : ¬ L2398 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_2398_disprove

theorem c3926_1811_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L1811 A op) := by
  intro claim
  exact (by unfold L1811; decide : ¬ L1811 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_1811_disprove

theorem c3926_4105_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L4105 A op) := by
  intro claim
  exact (by unfold L4105; decide : ¬ L4105 Bool m12) (claim Bool m12 (by unfold L3926; decide))
#print axioms c3926_4105_disprove

theorem c3926_3221_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L3221 A op) := by
  intro claim
  exact (by unfold L3221; decide : ¬ L3221 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_3221_disprove

theorem c3926_3188_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L3188 A op) := by
  intro claim
  exact (by unfold L3188; decide : ¬ L3188 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_3188_disprove

theorem c3926_4334_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L4334 A op) := by
  intro claim
  exact (by unfold L4334; decide : ¬ L4334 Bool m12) (claim Bool m12 (by unfold L3926; decide))
#print axioms c3926_4334_disprove
