import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L224 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) x)
def L1387 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z z) y) x))
def L2187 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) (op z y))
def L2466 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y y) x)) x)
def L2536 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y x) z)) x)
def L2602 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) x)) y)
def L2864 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y x)) x) z)
def L3187 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) x) z) w)
def L3630 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op z w) z))
def L3664 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) (op x x))
def L3772 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op y x))
def L3976 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z y)) y)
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

theorem c2536_2864_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2536 A op → L2864 A op) := by
  intro claim
  exact (by unfold L2864; decide : ¬ L2864 Bool m2) (claim Bool m2 (by unfold L2536; decide))
#print axioms c2536_2864_disprove

theorem c2536_2602_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2536 A op → L2602 A op) := by
  intro claim
  exact (by unfold L2602; decide : ¬ L2602 Bool m2) (claim Bool m2 (by unfold L2536; decide))
#print axioms c2536_2602_disprove

theorem c2536_1387_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2536 A op → L1387 A op) := by
  intro claim
  exact (by unfold L1387; decide : ¬ L1387 Bool m2) (claim Bool m2 (by unfold L2536; decide))
#print axioms c2536_1387_disprove

theorem c2536_3976_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2536 A op → L3976 A op) := by
  intro claim
  exact (by unfold L3976; decide : ¬ L3976 Bool m2) (claim Bool m2 (by unfold L2536; decide))
#print axioms c2536_3976_disprove

theorem c2536_2187_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2536 A op → L2187 A op) := by
  intro claim
  exact (by unfold L2187; decide : ¬ L2187 Bool m2) (claim Bool m2 (by unfold L2536; decide))
#print axioms c2536_2187_disprove

theorem c2536_3187_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2536 A op → L3187 A op) := by
  intro claim
  exact (by unfold L3187; decide : ¬ L3187 Bool m2) (claim Bool m2 (by unfold L2536; decide))
#print axioms c2536_3187_disprove

theorem c2536_3772_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2536 A op → L3772 A op) := by
  intro claim
  exact (by unfold L3772; decide : ¬ L3772 Bool m2) (claim Bool m2 (by unfold L2536; decide))
#print axioms c2536_3772_disprove

theorem c2536_3630_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2536 A op → L3630 A op) := by
  intro claim
  exact (by unfold L3630; decide : ¬ L3630 Bool m2) (claim Bool m2 (by unfold L2536; decide))
#print axioms c2536_3630_disprove
