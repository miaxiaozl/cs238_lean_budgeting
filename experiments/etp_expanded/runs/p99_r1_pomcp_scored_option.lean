import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L38 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x y)
def L140 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) z))
def L309 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y x))
def L310 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y y))
def L311 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op y z))
def L1724 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op x z) x))
def L2555 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) y)) y)
def L2784 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op x w)) z)
def L2983 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) z) z)
def L3463 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op (op y x) z))
def L3703 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) (op z y))
def L3856 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) (op u x))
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

theorem c311_310_prove : (∀ (A : Type) (op : A → A → A), L311 A op → L310 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c311_310_prove

theorem c311_309_prove : (∀ (A : Type) (op : A → A → A), L311 A op → L309 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c311_309_prove

theorem c311_3703_disprove : ¬ (∀ (A : Type) (op : A → A → A), L311 A op → L3703 A op) := by
  intro claim
  exact (by unfold L3703; decide : ¬ L3703 Bool m3) (claim Bool m3 (by unfold L311; decide))
#print axioms c311_3703_disprove

theorem c311_2983_disprove : ¬ (∀ (A : Type) (op : A → A → A), L311 A op → L2983 A op) := by
  intro claim
  exact (by unfold L2983; decide : ¬ L2983 Bool m0) (claim Bool m0 (by unfold L311; decide))
#print axioms c311_2983_disprove

theorem c311_140_disprove : ¬ (∀ (A : Type) (op : A → A → A), L311 A op → L140 A op) := by
  intro claim
  exact (by unfold L140; decide : ¬ L140 Bool m0) (claim Bool m0 (by unfold L311; decide))
#print axioms c311_140_disprove

theorem c311_2555_disprove : ¬ (∀ (A : Type) (op : A → A → A), L311 A op → L2555 A op) := by
  intro claim
  exact (by unfold L2555; decide : ¬ L2555 Bool m0) (claim Bool m0 (by unfold L311; decide))
#print axioms c311_2555_disprove

theorem c311_3463_prove : (∀ (A : Type) (op : A → A → A), L311 A op → L3463 A op) := by
  intro A op h x y z
  exact (h x (op y x) z)
#print axioms c311_3463_prove

theorem c311_2784_disprove : ¬ (∀ (A : Type) (op : A → A → A), L311 A op → L2784 A op) := by
  intro claim
  exact (by unfold L2784; decide : ¬ L2784 Bool m0) (claim Bool m0 (by unfold L311; decide))
#print axioms c311_2784_disprove

theorem c311_1724_disprove : ¬ (∀ (A : Type) (op : A → A → A), L311 A op → L1724 A op) := by
  intro claim
  exact (by unfold L1724; decide : ¬ L1724 Bool m0) (claim Bool m0 (by unfold L311; decide))
#print axioms c311_1724_disprove

theorem c311_3856_disprove : ¬ (∀ (A : Type) (op : A → A → A), L311 A op → L3856 A op) := by
  intro claim
  exact (by unfold L3856; decide : ¬ L3856 Bool m3) (claim Bool m3 (by unfold L311; decide))
#print axioms c311_3856_disprove
