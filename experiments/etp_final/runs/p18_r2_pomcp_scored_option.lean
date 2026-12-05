import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L319 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z y))
def L424 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op y (op z z))))
def L534 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op z (op w z))))
def L2147 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) z) (op x w))
def L2253 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op x x))) x)
def L2881 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x (op y y)) z) w)
def L3291 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op z (op x w)))
def L3535 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op z y) w))
def L4279 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op y (op z y))
def L4316 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op x (op z x))
def L4336 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op z (op w z))
def L4383 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op (op x y) y)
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

theorem c4336_4279_prove : (∀ (A : Type) (op : A → A → A), L4336 A op → L4279 A op) := by
  intro A op h x y z
  exact (h z x x y)
#print axioms c4336_4279_prove

theorem c4336_4316_prove : (∀ (A : Type) (op : A → A → A), L4336 A op → L4316 A op) := by
  intro A op h x y z
  exact (h z x y x)
#print axioms c4336_4316_prove

theorem c4336_2881_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4336 A op → L2881 A op) := by
  intro claim
  exact (by unfold L2881; decide : ¬ L2881 Bool m0) (claim Bool m0 (by unfold L4336; decide))
#print axioms c4336_2881_disprove

theorem c4336_534_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4336 A op → L534 A op) := by
  intro claim
  exact (by unfold L534; decide : ¬ L534 Bool m0) (claim Bool m0 (by unfold L4336; decide))
#print axioms c4336_534_disprove

theorem c4336_4383_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4336 A op → L4383 A op) := by
  intro claim
  exact (by unfold L4383; decide : ¬ L4383 Bool m2) (claim Bool m2 (by unfold L4336; decide))
#print axioms c4336_4383_disprove

theorem c4336_2253_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4336 A op → L2253 A op) := by
  intro claim
  exact (by unfold L2253; decide : ¬ L2253 Bool m0) (claim Bool m0 (by unfold L4336; decide))
#print axioms c4336_2253_disprove

theorem c4336_424_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4336 A op → L424 A op) := by
  intro claim
  exact (by unfold L424; decide : ¬ L424 Bool m0) (claim Bool m0 (by unfold L4336; decide))
#print axioms c4336_424_disprove

theorem c4336_2147_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4336 A op → L2147 A op) := by
  intro claim
  exact (by unfold L2147; decide : ¬ L2147 Bool m0) (claim Bool m0 (by unfold L4336; decide))
#print axioms c4336_2147_disprove

theorem c4336_3291_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4336 A op → L3291 A op) := by
  intro claim
  exact (by unfold L3291; decide : ¬ L3291 Bool m2) (claim Bool m2 (by unfold L4336; decide))
#print axioms c4336_3291_disprove

theorem c4336_3535_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4336 A op → L3535 A op) := by
  intro claim
  exact (by unfold L3535; decide : ¬ L3535 Bool m2) (claim Bool m2 (by unfold L4336; decide))
#print axioms c4336_3535_disprove
