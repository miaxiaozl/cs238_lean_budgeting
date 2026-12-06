import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L128 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y y) y))
def L661 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op z w) x)))
def L1765 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op x z) z))
def L2040 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) y) (op x x))
def L2799 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op y w)) x)
def L3403 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y (op y w)))
def L3959 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op x z)) z)
def L4067 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) x)
def L4133 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x y) z) x)
def L4618 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op z y) x)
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

theorem c4133_4067_prove : (∀ (A : Type) (op : A → A → A), L4133 A op → L4067 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c4133_4067_prove

theorem c4133_3959_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4133 A op → L3959 A op) := by
  intro claim
  exact (by unfold L3959; decide : ¬ L3959 Bool m3) (claim Bool m3 (by unfold L4133; decide))
#print axioms c4133_3959_disprove

theorem c4133_2040_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4133 A op → L2040 A op) := by
  intro claim
  exact (by unfold L2040; decide : ¬ L2040 Bool m0) (claim Bool m0 (by unfold L4133; decide))
#print axioms c4133_2040_disprove

theorem c4133_2799_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4133 A op → L2799 A op) := by
  intro claim
  exact (by unfold L2799; decide : ¬ L2799 Bool m0) (claim Bool m0 (by unfold L4133; decide))
#print axioms c4133_2799_disprove

theorem c4133_4618_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4133 A op → L4618 A op) := by
  intro claim
  exact (by unfold L4618; decide : ¬ L4618 Bool m3) (claim Bool m3 (by unfold L4133; decide))
#print axioms c4133_4618_disprove

theorem c4133_661_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4133 A op → L661 A op) := by
  intro claim
  exact (by unfold L661; decide : ¬ L661 Bool m0) (claim Bool m0 (by unfold L4133; decide))
#print axioms c4133_661_disprove

theorem c4133_3403_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4133 A op → L3403 A op) := by
  intro claim
  exact (by unfold L3403; decide : ¬ L3403 Bool m3) (claim Bool m3 (by unfold L4133; decide))
#print axioms c4133_3403_disprove

theorem c4133_128_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4133 A op → L128 A op) := by
  intro claim
  exact (by unfold L128; decide : ¬ L128 Bool m0) (claim Bool m0 (by unfold L4133; decide))
#print axioms c4133_128_disprove

theorem c4133_1765_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4133 A op → L1765 A op) := by
  intro claim
  exact (by unfold L1765; decide : ¬ L1765 Bool m0) (claim Bool m0 (by unfold L4133; decide))
#print axioms c4133_1765_disprove
