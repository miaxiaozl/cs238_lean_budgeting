import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L526 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op y z))))
def L1883 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op x (op y z)) (op w u))
def L2249 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x (op y z))) x)
def L2755 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op z x)) z)
def L3025 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) x) y)
def L3492 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op z x) y))
def L3737 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op y z))
def L4379 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, (op x (op y z)) = (op w (op u v))
def L4606 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) y) = (op (op y x) y)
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

theorem c4606_1883_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4606 A op → L1883 A op) := by
  intro claim
  exact (by unfold L1883; decide : ¬ L1883 Bool m0) (claim Bool m0 (by unfold L4606; decide))
#print axioms c4606_1883_disprove

theorem c4606_3492_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4606 A op → L3492 A op) := by
  intro claim
  exact (by unfold L3492; decide : ¬ L3492 Bool m1) (claim Bool m1 (by unfold L4606; decide))
#print axioms c4606_3492_disprove

theorem c4606_2249_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4606 A op → L2249 A op) := by
  intro claim
  exact (by unfold L2249; decide : ¬ L2249 Bool m0) (claim Bool m0 (by unfold L4606; decide))
#print axioms c4606_2249_disprove

theorem c4606_2755_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4606 A op → L2755 A op) := by
  intro claim
  exact (by unfold L2755; decide : ¬ L2755 Bool m0) (claim Bool m0 (by unfold L4606; decide))
#print axioms c4606_2755_disprove

theorem c4606_526_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4606 A op → L526 A op) := by
  intro claim
  exact (by unfold L526; decide : ¬ L526 Bool m0) (claim Bool m0 (by unfold L4606; decide))
#print axioms c4606_526_disprove

theorem c4606_3025_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4606 A op → L3025 A op) := by
  intro claim
  exact (by unfold L3025; decide : ¬ L3025 Bool m0) (claim Bool m0 (by unfold L4606; decide))
#print axioms c4606_3025_disprove

theorem c4606_3737_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4606 A op → L3737 A op) := by
  intro claim
  exact (by unfold L3737; decide : ¬ L3737 Bool m1) (claim Bool m1 (by unfold L4606; decide))
#print axioms c4606_3737_disprove

theorem c4606_4379_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4606 A op → L4379 A op) := by
  intro claim
  exact (by unfold L4379; decide : ¬ L4379 Bool m1) (claim Bool m1 (by unfold L4606; decide))
#print axioms c4606_4379_disprove
