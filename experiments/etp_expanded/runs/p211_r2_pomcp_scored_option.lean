import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L1377 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z y) z) w))
def L1583 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op y (op w z)))
def L1603 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op x x)))
def L2138 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) y) (op y y))
def L2993 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z y)) x) w)
def L3018 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z z)) z) w)
def L3258 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y (op x x)))
def L3326 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op x y)))
def L3347 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x (op y z)))
def L4580 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op w u) w)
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

theorem c3326_3258_prove : (∀ (A : Type) (op : A → A → A), L3326 A op → L3258 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3326_3258_prove

theorem c3326_2138_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3326 A op → L2138 A op) := by
  intro claim
  exact (by unfold L2138; decide : ¬ L2138 Bool m0) (claim Bool m0 (by unfold L3326; decide))
#print axioms c3326_2138_disprove

theorem c3326_2993_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3326 A op → L2993 A op) := by
  intro claim
  exact (by unfold L2993; decide : ¬ L2993 Bool m0) (claim Bool m0 (by unfold L3326; decide))
#print axioms c3326_2993_disprove

theorem c3326_1603_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3326 A op → L1603 A op) := by
  intro claim
  exact (by unfold L1603; decide : ¬ L1603 Bool m0) (claim Bool m0 (by unfold L3326; decide))
#print axioms c3326_1603_disprove

theorem c3326_1583_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3326 A op → L1583 A op) := by
  intro claim
  exact (by unfold L1583; decide : ¬ L1583 Bool m0) (claim Bool m0 (by unfold L3326; decide))
#print axioms c3326_1583_disprove

theorem c3326_3018_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3326 A op → L3018 A op) := by
  intro claim
  exact (by unfold L3018; decide : ¬ L3018 Bool m0) (claim Bool m0 (by unfold L3326; decide))
#print axioms c3326_3018_disprove

theorem c3326_1377_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3326 A op → L1377 A op) := by
  intro claim
  exact (by unfold L1377; decide : ¬ L1377 Bool m0) (claim Bool m0 (by unfold L3326; decide))
#print axioms c3326_1377_disprove

theorem c3326_4580_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3326 A op → L4580 A op) := by
  intro claim
  exact (by unfold L4580; decide : ¬ L4580 Bool m3) (claim Bool m3 (by unfold L3326; decide))
#print axioms c3326_4580_disprove

theorem c3326_3347_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3326 A op → L3347 A op) := by
  intro claim
  exact (by unfold L3347; decide : ¬ L3347 Bool m3) (claim Bool m3 (by unfold L3326; decide))
#print axioms c3326_3347_disprove
