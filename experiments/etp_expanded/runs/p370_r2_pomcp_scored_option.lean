import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L14 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x y))
def L26 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) y)
def L40 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y y)
def L1380 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z y) w) z))
def L1902 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x y)) (op z z))
def L2424 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op w y))) u)
def L2956 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) x) x)
def L3392 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x (op w y)))
def L3699 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) (op y y))
def L4326 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op y (op z w))
def L4418 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op (op z x) w)
def L4658 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x y) y) = (op (op y x) x)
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

theorem c1902_2956_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1902 A op → L2956 A op) := by
  intro claim
  exact (by unfold L2956; decide : ¬ L2956 Bool m6) (claim Bool m6 (by unfold L1902; decide))
#print axioms c1902_2956_disprove

theorem c1902_2424_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1902 A op → L2424 A op) := by
  intro claim
  exact (by unfold L2424; decide : ¬ L2424 Bool m6) (claim Bool m6 (by unfold L1902; decide))
#print axioms c1902_2424_disprove

theorem c1902_4658_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1902 A op → L4658 A op) := by
  intro claim
  exact (by unfold L4658; decide : ¬ L4658 Bool m6) (claim Bool m6 (by unfold L1902; decide))
#print axioms c1902_4658_disprove

theorem c1902_1380_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1902 A op → L1380 A op) := by
  intro claim
  exact (by unfold L1380; decide : ¬ L1380 Bool m6) (claim Bool m6 (by unfold L1902; decide))
#print axioms c1902_1380_disprove

theorem c1902_3699_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1902 A op → L3699 A op) := by
  intro claim
  exact (by unfold L3699; decide : ¬ L3699 Bool m6) (claim Bool m6 (by unfold L1902; decide))
#print axioms c1902_3699_disprove

theorem c1902_3392_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1902 A op → L3392 A op) := by
  intro claim
  exact (by unfold L3392; decide : ¬ L3392 Bool m6) (claim Bool m6 (by unfold L1902; decide))
#print axioms c1902_3392_disprove

theorem c1902_4326_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1902 A op → L4326 A op) := by
  intro claim
  exact (by unfold L4326; decide : ¬ L4326 Bool m6) (claim Bool m6 (by unfold L1902; decide))
#print axioms c1902_4326_disprove

theorem c1902_4418_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1902 A op → L4418 A op) := by
  intro claim
  exact (by unfold L4418; decide : ¬ L4418 Bool m6) (claim Bool m6 (by unfold L1902; decide))
#print axioms c1902_4418_disprove
