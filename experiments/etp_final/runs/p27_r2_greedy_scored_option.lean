import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L341 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z w))
def L353 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z w))
def L430 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x (op y y))))
def L578 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op z (op y w))))
def L945 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) (op x z)))
def L1194 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op z w)) z))
def L1841 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x y)) (op y y))
def L2086 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op x y) z) (op w u))
def L2390 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op y z))) y)
def L3093 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) z) z) x)
def L3813 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z y) (op z w))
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

theorem c3813_3093_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3813 A op → L3093 A op) := by
  intro claim
  exact (by unfold L3093; decide : ¬ L3093 Bool m0) (claim Bool m0 (by unfold L3813; decide))
#print axioms c3813_3093_disprove

theorem c3813_430_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3813 A op → L430 A op) := by
  intro claim
  exact (by unfold L430; decide : ¬ L430 Bool m0) (claim Bool m0 (by unfold L3813; decide))
#print axioms c3813_430_disprove

theorem c3813_2086_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3813 A op → L2086 A op) := by
  intro claim
  exact (by unfold L2086; decide : ¬ L2086 Bool m0) (claim Bool m0 (by unfold L3813; decide))
#print axioms c3813_2086_disprove

theorem c3813_1194_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3813 A op → L1194 A op) := by
  intro claim
  exact (by unfold L1194; decide : ¬ L1194 Bool m0) (claim Bool m0 (by unfold L3813; decide))
#print axioms c3813_1194_disprove

theorem c3813_945_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3813 A op → L945 A op) := by
  intro claim
  exact (by unfold L945; decide : ¬ L945 Bool m0) (claim Bool m0 (by unfold L3813; decide))
#print axioms c3813_945_disprove

theorem c3813_2390_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3813 A op → L2390 A op) := by
  intro claim
  exact (by unfold L2390; decide : ¬ L2390 Bool m0) (claim Bool m0 (by unfold L3813; decide))
#print axioms c3813_2390_disprove

theorem c3813_578_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3813 A op → L578 A op) := by
  intro claim
  exact (by unfold L578; decide : ¬ L578 Bool m0) (claim Bool m0 (by unfold L3813; decide))
#print axioms c3813_578_disprove

theorem c3813_1841_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3813 A op → L1841 A op) := by
  intro claim
  exact (by unfold L1841; decide : ¬ L1841 Bool m0) (claim Bool m0 (by unfold L3813; decide))
#print axioms c3813_1841_disprove
