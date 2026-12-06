import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L391 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) y)
def L1011 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op w z)))
def L1087 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op y y)) z))
def L1708 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z y) w))
def L1751 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z w) y))
def L2330 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y (op x y))) x)
def L3656 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op w u) w))
def L4067 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) x)
def L4161 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y x) z) y)
def L4571 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op w z) u)
def L4574 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w w) z)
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

theorem c4161_4574_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L4574 A op) := by
  intro claim
  exact (by unfold L4574; decide : ¬ L4574 Bool m5) (claim Bool m5 (by unfold L4161; decide))
#print axioms c4161_4574_disprove

theorem c4161_1087_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L1087 A op) := by
  intro claim
  exact (by unfold L1087; decide : ¬ L1087 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_1087_disprove

theorem c4161_1708_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L1708 A op) := by
  intro claim
  exact (by unfold L1708; decide : ¬ L1708 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_1708_disprove

theorem c4161_2330_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L2330 A op) := by
  intro claim
  exact (by unfold L2330; decide : ¬ L2330 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_2330_disprove

theorem c4161_4571_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L4571 A op) := by
  intro claim
  exact (by unfold L4571; decide : ¬ L4571 Bool m5) (claim Bool m5 (by unfold L4161; decide))
#print axioms c4161_4571_disprove

theorem c4161_3656_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L3656 A op) := by
  intro claim
  exact (by unfold L3656; decide : ¬ L3656 Bool m5) (claim Bool m5 (by unfold L4161; decide))
#print axioms c4161_3656_disprove

theorem c4161_1751_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L1751 A op) := by
  intro claim
  exact (by unfold L1751; decide : ¬ L1751 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_1751_disprove

theorem c4161_1011_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L1011 A op) := by
  intro claim
  exact (by unfold L1011; decide : ¬ L1011 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_1011_disprove
