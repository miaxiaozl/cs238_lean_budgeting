import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L142 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) x))
def L873 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x x) (op y y)))
def L1275 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x x) x) x))
def L1383 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z z) x) x))
def L1679 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op z w) w))
def L2360 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op z w))) y)
def L3071 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) x) z) x)
def L3186 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) x) z) z)
def L3763 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) (op y z))
def L4569 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w z) z)
def L4654 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op x y) z)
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

theorem c1383_2360_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1383 A op → L2360 A op) := by
  intro claim
  exact (by unfold L2360; decide : ¬ L2360 Bool m5) (claim Bool m5 (by unfold L1383; decide))
#print axioms c1383_2360_disprove

theorem c1383_4654_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1383 A op → L4654 A op) := by
  intro claim
  exact (by unfold L4654; decide : ¬ L4654 Bool m5) (claim Bool m5 (by unfold L1383; decide))
#print axioms c1383_4654_disprove

theorem c1383_1679_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1383 A op → L1679 A op) := by
  intro claim
  exact (by unfold L1679; decide : ¬ L1679 Bool m5) (claim Bool m5 (by unfold L1383; decide))
#print axioms c1383_1679_disprove

theorem c1383_3071_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1383 A op → L3071 A op) := by
  intro claim
  exact (by unfold L3071; decide : ¬ L3071 Bool m5) (claim Bool m5 (by unfold L1383; decide))
#print axioms c1383_3071_disprove

theorem c1383_3186_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1383 A op → L3186 A op) := by
  intro claim
  exact (by unfold L3186; decide : ¬ L3186 Bool m5) (claim Bool m5 (by unfold L1383; decide))
#print axioms c1383_3186_disprove

theorem c1383_873_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1383 A op → L873 A op) := by
  intro claim
  exact (by unfold L873; decide : ¬ L873 Bool m5) (claim Bool m5 (by unfold L1383; decide))
#print axioms c1383_873_disprove

theorem c1383_3763_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1383 A op → L3763 A op) := by
  intro claim
  exact (by unfold L3763; decide : ¬ L3763 Bool m5) (claim Bool m5 (by unfold L1383; decide))
#print axioms c1383_3763_disprove

theorem c1383_4569_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1383 A op → L4569 A op) := by
  intro claim
  exact (by unfold L4569; decide : ¬ L4569 Bool m5) (claim Bool m5 (by unfold L1383; decide))
#print axioms c1383_4569_disprove
