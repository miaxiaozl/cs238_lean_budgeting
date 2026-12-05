import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L153 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y x))
def L154 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y y))
def L1103 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op z z)) w))
def L1553 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x (op x y)))
def L1637 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op (op y y) x))
def L1753 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z w) w))
def L1795 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z y) z))
def L2682 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op z x)) w)
def L2770 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x x)) x)
def L4262 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) u) x)
def L4462 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z z) z)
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

theorem c2682_2770_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2682 A op → L2770 A op) := by
  intro claim
  exact (by unfold L2770; decide : ¬ L2770 Bool m12) (claim Bool m12 (by unfold L2682; decide))
#print axioms c2682_2770_disprove
