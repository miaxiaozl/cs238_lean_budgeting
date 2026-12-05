import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L364 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y x) x)
def L391 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) y)
def L399 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) y)
def L637 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op x z) z)))
def L1190 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op z z)) z))
def L1561 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x (op z y)))
def L1779 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op y y) w))
def L2024 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op w x))
def L2476 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y z) x)) x)
def L3600 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y x) y))
def L4642 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op z x) x)
def L4643 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op z x) y)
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

theorem c2024_2476_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2024 A op → L2476 A op) := by
  intro claim
  exact (by unfold L2476; decide : ¬ L2476 Bool m5) (claim Bool m5 (by unfold L2024; decide))
#print axioms c2024_2476_disprove

theorem c2024_637_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2024 A op → L637 A op) := by
  intro claim
  exact (by unfold L637; decide : ¬ L637 Bool m5) (claim Bool m5 (by unfold L2024; decide))
#print axioms c2024_637_disprove

theorem c2024_1779_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2024 A op → L1779 A op) := by
  intro claim
  exact (by unfold L1779; decide : ¬ L1779 Bool m5) (claim Bool m5 (by unfold L2024; decide))
#print axioms c2024_1779_disprove

theorem c2024_1561_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2024 A op → L1561 A op) := by
  intro claim
  exact (by unfold L1561; decide : ¬ L1561 Bool m5) (claim Bool m5 (by unfold L2024; decide))
#print axioms c2024_1561_disprove

theorem c2024_1190_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2024 A op → L1190 A op) := by
  intro claim
  exact (by unfold L1190; decide : ¬ L1190 Bool m5) (claim Bool m5 (by unfold L2024; decide))
#print axioms c2024_1190_disprove

theorem c391_4642_prove : (∀ (A : Type) (op : A → A → A), L391 A op → L4642 A op) := by
  intro A op h x y z
  exact (Eq.symm (h (op z x) x y))
#print axioms c391_4642_prove

theorem c2024_3600_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2024 A op → L3600 A op) := by
  intro claim
  exact (by unfold L3600; decide : ¬ L3600 Bool m5) (claim Bool m5 (by unfold L2024; decide))
#print axioms c2024_3600_disprove

theorem c2024_4643_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2024 A op → L4643 A op) := by
  intro claim
  exact (by unfold L4643; decide : ¬ L4643 Bool m5) (claim Bool m5 (by unfold L2024; decide))
#print axioms c2024_4643_disprove

theorem c399_4642_prove : (∀ (A : Type) (op : A → A → A), L399 A op → L4642 A op) := by
  intro A op h x y z
  exact (h (op x y) x z)
#print axioms c399_4642_prove
