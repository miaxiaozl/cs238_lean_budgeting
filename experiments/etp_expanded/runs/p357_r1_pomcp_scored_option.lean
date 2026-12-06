import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L456 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z (op z z))))
def L1077 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op x y)) z))
def L2102 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) y) (op y z))
def L2272 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y (op y z))) w)
def L2827 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w y)) y)
def L3029 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) y) x)
def L3081 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) y) z) x)
def L3815 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z y) (op w y))
def L4176 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) x) z)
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

theorem c4176_3081_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4176 A op → L3081 A op) := by
  intro claim
  exact (by unfold L3081; decide : ¬ L3081 Bool m0) (claim Bool m0 (by unfold L4176; decide))
#print axioms c4176_3081_disprove

theorem c4176_456_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4176 A op → L456 A op) := by
  intro claim
  exact (by unfold L456; decide : ¬ L456 Bool m0) (claim Bool m0 (by unfold L4176; decide))
#print axioms c4176_456_disprove

theorem c4176_3029_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4176 A op → L3029 A op) := by
  intro claim
  exact (by unfold L3029; decide : ¬ L3029 Bool m0) (claim Bool m0 (by unfold L4176; decide))
#print axioms c4176_3029_disprove

theorem c4176_3815_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4176 A op → L3815 A op) := by
  intro claim
  exact (by unfold L3815; decide : ¬ L3815 Bool m6) (claim Bool m6 (by unfold L4176; decide))
#print axioms c4176_3815_disprove

theorem c4176_2272_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4176 A op → L2272 A op) := by
  intro claim
  exact (by unfold L2272; decide : ¬ L2272 Bool m0) (claim Bool m0 (by unfold L4176; decide))
#print axioms c4176_2272_disprove

theorem c4176_1077_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4176 A op → L1077 A op) := by
  intro claim
  exact (by unfold L1077; decide : ¬ L1077 Bool m0) (claim Bool m0 (by unfold L4176; decide))
#print axioms c4176_1077_disprove

theorem c4176_2102_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4176 A op → L2102 A op) := by
  intro claim
  exact (by unfold L2102; decide : ¬ L2102 Bool m0) (claim Bool m0 (by unfold L4176; decide))
#print axioms c4176_2102_disprove

theorem c4176_2827_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4176 A op → L2827 A op) := by
  intro claim
  exact (by unfold L2827; decide : ¬ L2827 Bool m0) (claim Bool m0 (by unfold L4176; decide))
#print axioms c4176_2827_disprove
