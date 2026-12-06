import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L452 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z (op y z))))
def L798 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w y) z)))
def L1216 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w w)) u))
def L1932 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y y)) (op x y))
def L2591 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z y) y)) w)
def L3484 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op (op y y) x))
def L4257 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) w) x)
def L4297 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op y (op z z))
def L4380 (A : Type) (op : A → A → A) := ∀ x : A, (op x (op x x)) = (op (op x x) x)
def L4399 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op (op x y) y)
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

theorem c4399_2591_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4399 A op → L2591 A op) := by
  intro claim
  exact (by unfold L2591; decide : ¬ L2591 Bool m0) (claim Bool m0 (by unfold L4399; decide))
#print axioms c4399_2591_disprove

theorem c4399_4380_prove : (∀ (A : Type) (op : A → A → A), L4399 A op → L4380 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c4399_4380_prove

theorem c4399_452_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4399 A op → L452 A op) := by
  intro claim
  exact (by unfold L452; decide : ¬ L452 Bool m0) (claim Bool m0 (by unfold L4399; decide))
#print axioms c4399_452_disprove

theorem c4399_1216_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4399 A op → L1216 A op) := by
  intro claim
  exact (by unfold L1216; decide : ¬ L1216 Bool m0) (claim Bool m0 (by unfold L4399; decide))
#print axioms c4399_1216_disprove

theorem c4399_3484_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4399 A op → L3484 A op) := by
  intro claim
  exact (by unfold L3484; decide : ¬ L3484 Bool m8) (claim Bool m8 (by unfold L4399; decide))
#print axioms c4399_3484_disprove

theorem c4399_798_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4399 A op → L798 A op) := by
  intro claim
  exact (by unfold L798; decide : ¬ L798 Bool m0) (claim Bool m0 (by unfold L4399; decide))
#print axioms c4399_798_disprove

theorem c4399_4297_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4399 A op → L4297 A op) := by
  intro claim
  exact (by unfold L4297; decide : ¬ L4297 Bool m8) (claim Bool m8 (by unfold L4399; decide))
#print axioms c4399_4297_disprove

theorem c4399_1932_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4399 A op → L1932 A op) := by
  intro claim
  exact (by unfold L1932; decide : ¬ L1932 Bool m0) (claim Bool m0 (by unfold L4399; decide))
#print axioms c4399_1932_disprove

theorem c4399_4257_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4399 A op → L4257 A op) := by
  intro claim
  exact (by unfold L4257; decide : ¬ L4257 Bool m8) (claim Bool m8 (by unfold L4399; decide))
#print axioms c4399_4257_disprove
