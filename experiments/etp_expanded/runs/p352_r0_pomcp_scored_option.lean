import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L76 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op y y)))
def L734 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op z z) w)))
def L1597 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op z (op z w)))
def L1657 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op (op y y) x))
def L1745 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z y) w))
def L3034 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) z) x)
def L3503 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op z w) x))
def L4087 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y x) z) y)
def L4344 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op y (op x z))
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

theorem c1657_4087_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1657 A op → L4087 A op) := by
  intro claim
  exact (by unfold L4087; decide : ¬ L4087 Bool m1) (claim Bool m1 (by unfold L1657; decide))
#print axioms c1657_4087_disprove

theorem c1657_1597_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1657 A op → L1597 A op) := by
  intro claim
  exact (by unfold L1597; decide : ¬ L1597 Bool m1) (claim Bool m1 (by unfold L1657; decide))
#print axioms c1657_1597_disprove

theorem c1657_734_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1657 A op → L734 A op) := by
  intro claim
  exact (by unfold L734; decide : ¬ L734 Bool m1) (claim Bool m1 (by unfold L1657; decide))
#print axioms c1657_734_disprove

theorem c1657_1745_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1657 A op → L1745 A op) := by
  intro claim
  exact (by unfold L1745; decide : ¬ L1745 Bool m1) (claim Bool m1 (by unfold L1657; decide))
#print axioms c1657_1745_disprove

theorem c1657_3503_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1657 A op → L3503 A op) := by
  intro claim
  exact (by unfold L3503; decide : ¬ L3503 Bool m1) (claim Bool m1 (by unfold L1657; decide))
#print axioms c1657_3503_disprove

theorem c1657_3034_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1657 A op → L3034 A op) := by
  intro claim
  exact (by unfold L3034; decide : ¬ L3034 Bool m1) (claim Bool m1 (by unfold L1657; decide))
#print axioms c1657_3034_disprove

theorem c1657_76_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1657 A op → L76 A op) := by
  intro claim
  exact (by unfold L76; decide : ¬ L76 Bool m1) (claim Bool m1 (by unfold L1657; decide))
#print axioms c1657_76_disprove

theorem c1657_4344_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1657 A op → L4344 A op) := by
  intro claim
  exact (by unfold L4344; decide : ¬ L4344 Bool m1) (claim Bool m1 (by unfold L1657; decide))
#print axioms c1657_4344_disprove
