import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L10 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y x))
def L101 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x y) x))
def L489 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op y z))))
def L1223 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op (op (op x x) x) x))
def L1225 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op x x) y) x))
def L1633 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op (op x y) z))
def L1707 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op z y) z))
def L2504 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x y) x)) y)
def L3185 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) x) z) y)
def L3604 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y y) y))
def L3904 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op z y)) w)
def L4682 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op y w) z)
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

theorem c1225_1223_prove : (∀ (A : Type) (op : A → A → A), L1225 A op → L1223 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c1225_1223_prove

theorem c1225_1707_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1225 A op → L1707 A op) := by
  intro claim
  exact (by unfold L1707; decide : ¬ L1707 Bool m4) (claim Bool m4 (by unfold L1225; decide))
#print axioms c1225_1707_disprove

theorem c1225_489_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1225 A op → L489 A op) := by
  intro claim
  exact (by unfold L489; decide : ¬ L489 Bool m4) (claim Bool m4 (by unfold L1225; decide))
#print axioms c1225_489_disprove

theorem c1225_3185_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1225 A op → L3185 A op) := by
  intro claim
  exact (by unfold L3185; decide : ¬ L3185 Bool m4) (claim Bool m4 (by unfold L1225; decide))
#print axioms c1225_3185_disprove

theorem c1225_4682_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1225 A op → L4682 A op) := by
  intro claim
  exact (by unfold L4682; decide : ¬ L4682 Bool m4) (claim Bool m4 (by unfold L1225; decide))
#print axioms c1225_4682_disprove

theorem c1225_2504_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1225 A op → L2504 A op) := by
  intro claim
  exact (by unfold L2504; decide : ¬ L2504 Bool m4) (claim Bool m4 (by unfold L1225; decide))
#print axioms c1225_2504_disprove

theorem c1225_3904_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1225 A op → L3904 A op) := by
  intro claim
  exact (by unfold L3904; decide : ¬ L3904 Bool m4) (claim Bool m4 (by unfold L1225; decide))
#print axioms c1225_3904_disprove

theorem c1225_3604_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1225 A op → L3604 A op) := by
  intro claim
  exact (by unfold L3604; decide : ¬ L3604 Bool m4) (claim Bool m4 (by unfold L1225; decide))
#print axioms c1225_3604_disprove

theorem c1225_1633_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1225 A op → L1633 A op) := by
  intro claim
  exact (by unfold L1633; decide : ¬ L1633 Bool m4) (claim Bool m4 (by unfold L1225; decide))
#print axioms c1225_1633_disprove
