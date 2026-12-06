import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L23 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) x)
def L31 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) x)
def L374 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x x) x)
def L1562 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x (op z z)))
def L1596 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op z z)))
def L1938 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y y)) (op z y))
def L2351 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z y))) x)
def L2395 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op y w))) z)
def L2847 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op (op x (op x x)) x) x)
def L2949 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op y y)) y) x)
def L3688 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y y) (op y y))
def L4215 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z y) y) w)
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

theorem c2949_1938_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2949 A op → L1938 A op) := by
  intro claim
  exact (by unfold L1938; decide : ¬ L1938 Bool m6) (claim Bool m6 (by unfold L2949; decide))
#print axioms c2949_1938_disprove

theorem c2949_374_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2949 A op → L374 A op) := by
  intro claim
  exact (by unfold L374; decide : ¬ L374 Bool m6) (claim Bool m6 (by unfold L2949; decide))
#print axioms c2949_374_disprove

theorem c2949_2395_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2949 A op → L2395 A op) := by
  intro claim
  exact (by unfold L2395; decide : ¬ L2395 Bool m6) (claim Bool m6 (by unfold L2949; decide))
#print axioms c2949_2395_disprove

theorem c2949_1562_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2949 A op → L1562 A op) := by
  intro claim
  exact (by unfold L1562; decide : ¬ L1562 Bool m6) (claim Bool m6 (by unfold L2949; decide))
#print axioms c2949_1562_disprove

theorem c2949_1596_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2949 A op → L1596 A op) := by
  intro claim
  exact (by unfold L1596; decide : ¬ L1596 Bool m6) (claim Bool m6 (by unfold L2949; decide))
#print axioms c2949_1596_disprove

theorem c2949_2351_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2949 A op → L2351 A op) := by
  intro claim
  exact (by unfold L2351; decide : ¬ L2351 Bool m6) (claim Bool m6 (by unfold L2949; decide))
#print axioms c2949_2351_disprove

theorem c2949_2847_prove : (∀ (A : Type) (op : A → A → A), L2949 A op → L2847 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c2949_2847_prove

theorem c2949_3688_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2949 A op → L3688 A op) := by
  intro claim
  exact (by unfold L3688; decide : ¬ L3688 Bool m10) (claim Bool m10 (by unfold L2949; decide))
#print axioms c2949_3688_disprove

theorem c2949_4215_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2949 A op → L4215 A op) := by
  intro claim
  exact (by unfold L4215; decide : ¬ L4215 Bool m6) (claim Bool m6 (by unfold L2949; decide))
#print axioms c2949_4215_disprove
