import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L297 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) y) w)
def L332 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op x x))
def L334 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x z))
def L504 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op x (op y y))))
def L689 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op z x) w)))
def L949 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) (op y z)))
def L1247 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y x) z) w))
def L2377 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op x w))) y)
def L2756 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op z x)) w)
def L2995 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z y)) y) y)
def L3547 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op x x) z))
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

theorem c3547_504_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3547 A op → L504 A op) := by
  intro claim
  exact (by unfold L504; decide : ¬ L504 Bool m0) (claim Bool m0 (by unfold L3547; decide))
#print axioms c3547_504_disprove

theorem c3547_1247_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3547 A op → L1247 A op) := by
  intro claim
  exact (by unfold L1247; decide : ¬ L1247 Bool m0) (claim Bool m0 (by unfold L3547; decide))
#print axioms c3547_1247_disprove

theorem c3547_949_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3547 A op → L949 A op) := by
  intro claim
  exact (by unfold L949; decide : ¬ L949 Bool m0) (claim Bool m0 (by unfold L3547; decide))
#print axioms c3547_949_disprove

theorem c3547_2995_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3547 A op → L2995 A op) := by
  intro claim
  exact (by unfold L2995; decide : ¬ L2995 Bool m0) (claim Bool m0 (by unfold L3547; decide))
#print axioms c3547_2995_disprove

theorem c3547_297_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3547 A op → L297 A op) := by
  intro claim
  exact (by unfold L297; decide : ¬ L297 Bool m0) (claim Bool m0 (by unfold L3547; decide))
#print axioms c3547_297_disprove

theorem c3547_689_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3547 A op → L689 A op) := by
  intro claim
  exact (by unfold L689; decide : ¬ L689 Bool m0) (claim Bool m0 (by unfold L3547; decide))
#print axioms c3547_689_disprove

theorem c3547_2756_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3547 A op → L2756 A op) := by
  intro claim
  exact (by unfold L2756; decide : ¬ L2756 Bool m0) (claim Bool m0 (by unfold L3547; decide))
#print axioms c3547_2756_disprove

theorem c3547_2377_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3547 A op → L2377 A op) := by
  intro claim
  exact (by unfold L2377; decide : ¬ L2377 Bool m0) (claim Bool m0 (by unfold L3547; decide))
#print axioms c3547_2377_disprove
