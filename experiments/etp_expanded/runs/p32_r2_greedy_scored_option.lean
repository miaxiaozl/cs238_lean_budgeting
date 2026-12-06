import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L103 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) z))
def L459 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z (op w y))))
def L565 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y (op z w))))
def L1136 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op z y)) w))
def L1209 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w z)) z))
def L1235 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op x y) z) y))
def L1501 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z (op x w)))
def L1941 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op x x))
def L2662 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op x y)) x)
def L4471 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op x x) z)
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

theorem c459_1209_disprove : ¬ (∀ (A : Type) (op : A → A → A), L459 A op → L1209 A op) := by
  intro claim
  exact (by unfold L1209; decide : ¬ L1209 Bool m12) (claim Bool m12 (by unfold L459; decide))
#print axioms c459_1209_disprove

theorem c459_1136_disprove : ¬ (∀ (A : Type) (op : A → A → A), L459 A op → L1136 A op) := by
  intro claim
  exact (by unfold L1136; decide : ¬ L1136 Bool m12) (claim Bool m12 (by unfold L459; decide))
#print axioms c459_1136_disprove

theorem c459_565_disprove : ¬ (∀ (A : Type) (op : A → A → A), L459 A op → L565 A op) := by
  intro claim
  exact (by unfold L565; decide : ¬ L565 Bool m12) (claim Bool m12 (by unfold L459; decide))
#print axioms c459_565_disprove
