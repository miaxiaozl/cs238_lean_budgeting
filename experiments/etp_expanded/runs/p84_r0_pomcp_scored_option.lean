import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L75 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op y x)))
def L86 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y x)))
def L94 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w x)))
def L593 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op y x))))
def L964 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op y x)))
def L1205 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w y)) w))
def L1743 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op z y) y))
def L2112 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) (op y y))
def L2401 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op z x))) w)
def L3243 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) w) y)
def L3949 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op z w)) w)
def L4228 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z z) x) w)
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

theorem c964_1205_disprove : ¬ (∀ (A : Type) (op : A → A → A), L964 A op → L1205 A op) := by
  intro claim
  exact (by unfold L1205; decide : ¬ L1205 Bool m10) (claim Bool m10 (by unfold L964; decide))
#print axioms c964_1205_disprove

theorem c964_2112_disprove : ¬ (∀ (A : Type) (op : A → A → A), L964 A op → L2112 A op) := by
  intro claim
  exact (by unfold L2112; decide : ¬ L2112 Bool m10) (claim Bool m10 (by unfold L964; decide))
#print axioms c964_2112_disprove

theorem c964_3949_disprove : ¬ (∀ (A : Type) (op : A → A → A), L964 A op → L3949 A op) := by
  intro claim
  exact (by unfold L3949; decide : ¬ L3949 Bool m10) (claim Bool m10 (by unfold L964; decide))
#print axioms c964_3949_disprove

theorem c964_1743_disprove : ¬ (∀ (A : Type) (op : A → A → A), L964 A op → L1743 A op) := by
  intro claim
  exact (by unfold L1743; decide : ¬ L1743 Bool m10) (claim Bool m10 (by unfold L964; decide))
#print axioms c964_1743_disprove

theorem c964_3243_disprove : ¬ (∀ (A : Type) (op : A → A → A), L964 A op → L3243 A op) := by
  intro claim
  exact (by unfold L3243; decide : ¬ L3243 Bool m10) (claim Bool m10 (by unfold L964; decide))
#print axioms c964_3243_disprove

theorem c964_4228_disprove : ¬ (∀ (A : Type) (op : A → A → A), L964 A op → L4228 A op) := by
  intro claim
  exact (by unfold L4228; decide : ¬ L4228 Bool m10) (claim Bool m10 (by unfold L964; decide))
#print axioms c964_4228_disprove

theorem c964_2401_disprove : ¬ (∀ (A : Type) (op : A → A → A), L964 A op → L2401 A op) := by
  intro claim
  exact (by unfold L2401; decide : ¬ L2401 Bool m10) (claim Bool m10 (by unfold L964; decide))
#print axioms c964_2401_disprove
