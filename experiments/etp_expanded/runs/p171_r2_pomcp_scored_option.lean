import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L23 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) x)
def L906 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y x) (op x x)))
def L1666 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op z x) z))
def L1993 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op x y))
def L2427 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w z))) z)
def L2502 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x x) z)) w)
def L2605 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) y)) x)
def L2644 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op (op x x) (op x x)) x)
def L2715 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op y z)) w)
def L4513 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op x y) w)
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

theorem c2644_4513_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2644 A op → L4513 A op) := by
  intro claim
  exact (by unfold L4513; decide : ¬ L4513 Bool m2) (claim Bool m2 (by unfold L2644; decide))
#print axioms c2644_4513_disprove

theorem c2644_2502_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2644 A op → L2502 A op) := by
  intro claim
  exact (by unfold L2502; decide : ¬ L2502 Bool m2) (claim Bool m2 (by unfold L2644; decide))
#print axioms c2644_2502_disprove

theorem c2644_2715_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2644 A op → L2715 A op) := by
  intro claim
  exact (by unfold L2715; decide : ¬ L2715 Bool m2) (claim Bool m2 (by unfold L2644; decide))
#print axioms c2644_2715_disprove

theorem c2644_1666_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2644 A op → L1666 A op) := by
  intro claim
  exact (by unfold L1666; decide : ¬ L1666 Bool m2) (claim Bool m2 (by unfold L2644; decide))
#print axioms c2644_1666_disprove

theorem c2644_2605_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2644 A op → L2605 A op) := by
  intro claim
  exact (by unfold L2605; decide : ¬ L2605 Bool m8) (claim Bool m8 (by unfold L2644; decide))
#print axioms c2644_2605_disprove

theorem c2644_2427_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2644 A op → L2427 A op) := by
  intro claim
  exact (by unfold L2427; decide : ¬ L2427 Bool m2) (claim Bool m2 (by unfold L2644; decide))
#print axioms c2644_2427_disprove

theorem c2644_1993_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2644 A op → L1993 A op) := by
  intro claim
  exact (by unfold L1993; decide : ¬ L1993 Bool m2) (claim Bool m2 (by unfold L2644; decide))
#print axioms c2644_1993_disprove

theorem c2644_906_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2644 A op → L906 A op) := by
  intro claim
  exact (by unfold L906; decide : ¬ L906 Bool m2) (claim Bool m2 (by unfold L2644; decide))
#print axioms c2644_906_disprove
