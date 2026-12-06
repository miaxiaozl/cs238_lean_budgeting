import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L11 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y y))
def L16 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y x))
def L443 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op y (op z y))))
def L1929 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y x)) (op z z))
def L2737 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op x y)) y)
def L2776 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x y)) z)
def L2873 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op y y)) x) y)
def L3101 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op x y) z) w) u)
def L3466 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op (op y y) z))
def L3694 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) (op x x))
def L4192 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) x) y)
def L4456 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z y) x)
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

theorem c1929_2873_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1929 A op → L2873 A op) := by
  intro claim
  exact (by unfold L2873; decide : ¬ L2873 Bool m6) (claim Bool m6 (by unfold L1929; decide))
#print axioms c1929_2873_disprove

theorem c1929_4192_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1929 A op → L4192 A op) := by
  intro claim
  exact (by unfold L4192; decide : ¬ L4192 Bool m6) (claim Bool m6 (by unfold L1929; decide))
#print axioms c1929_4192_disprove

theorem c1929_3694_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1929 A op → L3694 A op) := by
  intro claim
  exact (by unfold L3694; decide : ¬ L3694 Bool m6) (claim Bool m6 (by unfold L1929; decide))
#print axioms c1929_3694_disprove

theorem c1929_443_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1929 A op → L443 A op) := by
  intro claim
  exact (by unfold L443; decide : ¬ L443 Bool m6) (claim Bool m6 (by unfold L1929; decide))
#print axioms c1929_443_disprove

theorem c1929_3101_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1929 A op → L3101 A op) := by
  intro claim
  exact (by unfold L3101; decide : ¬ L3101 Bool m6) (claim Bool m6 (by unfold L1929; decide))
#print axioms c1929_3101_disprove

theorem c1929_4456_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1929 A op → L4456 A op) := by
  intro claim
  exact (by unfold L4456; decide : ¬ L4456 Bool m6) (claim Bool m6 (by unfold L1929; decide))
#print axioms c1929_4456_disprove

theorem c1929_3466_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1929 A op → L3466 A op) := by
  intro claim
  exact (by unfold L3466; decide : ¬ L3466 Bool m6) (claim Bool m6 (by unfold L1929; decide))
#print axioms c1929_3466_disprove
