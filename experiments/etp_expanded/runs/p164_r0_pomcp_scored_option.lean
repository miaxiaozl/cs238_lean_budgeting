import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L10 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y x))
def L69 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z y)))
def L426 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x (op x x))))
def L432 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op x (op z x))))
def L1055 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op z x)) x))
def L1203 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w y)) y))
def L2215 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op x w))
def L2280 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y (op z y))) w)
def L2619 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) x)) y)
def L3374 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z (op w x)))
def L3786 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op x y))
def L3820 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) (op x y))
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

theorem c432_426_prove : (∀ (A : Type) (op : A → A → A), L432 A op → L426 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c432_426_prove

theorem c432_2215_disprove : ¬ (∀ (A : Type) (op : A → A → A), L432 A op → L2215 A op) := by
  intro claim
  exact (by unfold L2215; decide : ¬ L2215 Bool m4) (claim Bool m4 (by unfold L432; decide))
#print axioms c432_2215_disprove

theorem c432_69_disprove : ¬ (∀ (A : Type) (op : A → A → A), L432 A op → L69 A op) := by
  intro claim
  exact (by unfold L69; decide : ¬ L69 Bool m4) (claim Bool m4 (by unfold L432; decide))
#print axioms c432_69_disprove

theorem c432_3786_disprove : ¬ (∀ (A : Type) (op : A → A → A), L432 A op → L3786 A op) := by
  intro claim
  exact (by unfold L3786; decide : ¬ L3786 Bool m4) (claim Bool m4 (by unfold L432; decide))
#print axioms c432_3786_disprove

theorem c432_1203_disprove : ¬ (∀ (A : Type) (op : A → A → A), L432 A op → L1203 A op) := by
  intro claim
  exact (by unfold L1203; decide : ¬ L1203 Bool m4) (claim Bool m4 (by unfold L432; decide))
#print axioms c432_1203_disprove

theorem c432_3820_disprove : ¬ (∀ (A : Type) (op : A → A → A), L432 A op → L3820 A op) := by
  intro claim
  exact (by unfold L3820; decide : ¬ L3820 Bool m4) (claim Bool m4 (by unfold L432; decide))
#print axioms c432_3820_disprove

theorem c432_2619_disprove : ¬ (∀ (A : Type) (op : A → A → A), L432 A op → L2619 A op) := by
  intro claim
  exact (by unfold L2619; decide : ¬ L2619 Bool m4) (claim Bool m4 (by unfold L432; decide))
#print axioms c432_2619_disprove

theorem c432_2280_disprove : ¬ (∀ (A : Type) (op : A → A → A), L432 A op → L2280 A op) := by
  intro claim
  exact (by unfold L2280; decide : ¬ L2280 Bool m4) (claim Bool m4 (by unfold L432; decide))
#print axioms c432_2280_disprove

theorem c432_3374_disprove : ¬ (∀ (A : Type) (op : A → A → A), L432 A op → L3374 A op) := by
  intro claim
  exact (by unfold L3374; decide : ¬ L3374 Bool m4) (claim Bool m4 (by unfold L432; decide))
#print axioms c432_3374_disprove
