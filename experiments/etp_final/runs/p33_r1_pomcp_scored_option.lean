import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L11 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y y))
def L29 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) y)
def L380 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) x)
def L458 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z (op w x))))
def L497 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z (op w z))))
def L2095 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) x) (op z z))
def L2488 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y z) w)) x)
def L2667 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op x z)) z)
def L2847 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op (op x (op x x)) x) x)
def L2900 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op x x)) x) y)
def L3023 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z z)) w) u)
def L3368 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op y z)))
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

theorem c2900_2847_prove : (∀ (A : Type) (op : A → A → A), L2900 A op → L2847 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c2900_2847_prove

theorem c2900_2488_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2900 A op → L2488 A op) := by
  intro claim
  exact (by unfold L2488; decide : ¬ L2488 Bool m6) (claim Bool m6 (by unfold L2900; decide))
#print axioms c2900_2488_disprove

theorem c2900_3023_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2900 A op → L3023 A op) := by
  intro claim
  exact (by unfold L3023; decide : ¬ L3023 Bool m6) (claim Bool m6 (by unfold L2900; decide))
#print axioms c2900_3023_disprove

theorem c2900_458_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2900 A op → L458 A op) := by
  intro claim
  exact (by unfold L458; decide : ¬ L458 Bool m6) (claim Bool m6 (by unfold L2900; decide))
#print axioms c2900_458_disprove

theorem c2900_2667_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2900 A op → L2667 A op) := by
  intro claim
  exact (by unfold L2667; decide : ¬ L2667 Bool m6) (claim Bool m6 (by unfold L2900; decide))
#print axioms c2900_2667_disprove

theorem c2900_497_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2900 A op → L497 A op) := by
  intro claim
  exact (by unfold L497; decide : ¬ L497 Bool m6) (claim Bool m6 (by unfold L2900; decide))
#print axioms c2900_497_disprove

theorem c2900_2095_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2900 A op → L2095 A op) := by
  intro claim
  exact (by unfold L2095; decide : ¬ L2095 Bool m6) (claim Bool m6 (by unfold L2900; decide))
#print axioms c2900_2095_disprove

theorem c2900_380_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2900 A op → L380 A op) := by
  intro claim
  exact (by unfold L380; decide : ¬ L380 Bool m6) (claim Bool m6 (by unfold L2900; decide))
#print axioms c2900_380_disprove

theorem c2900_3368_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2900 A op → L3368 A op) := by
  intro claim
  exact (by unfold L3368; decide : ¬ L3368 Bool m6) (claim Bool m6 (by unfold L2900; decide))
#print axioms c2900_3368_disprove
