import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L93 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op z w)))
def L1193 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op z w)) y))
def L2522 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) z)) y)
def L2526 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x z) w)) y)
def L2782 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op x w)) x)
def L2868 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y x)) z) x)
def L3216 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) z) y) z)
def L4236 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z z) z) w)
def L4416 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op z x) y)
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

theorem c2868_2782_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2868 A op → L2782 A op) := by
  intro claim
  exact (by unfold L2782; decide : ¬ L2782 Bool m12) (claim Bool m12 (by unfold L2868; decide))
#print axioms c2868_2782_disprove

theorem c2868_2522_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2868 A op → L2522 A op) := by
  intro claim
  exact (by unfold L2522; decide : ¬ L2522 Bool m10) (claim Bool m10 (by unfold L2868; decide))
#print axioms c2868_2522_disprove

theorem c2868_3216_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2868 A op → L3216 A op) := by
  intro claim
  exact (by unfold L3216; decide : ¬ L3216 Bool m10) (claim Bool m10 (by unfold L2868; decide))
#print axioms c2868_3216_disprove

theorem c2868_93_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2868 A op → L93 A op) := by
  intro claim
  exact (by unfold L93; decide : ¬ L93 Bool m10) (claim Bool m10 (by unfold L2868; decide))
#print axioms c2868_93_disprove

theorem c2868_1193_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2868 A op → L1193 A op) := by
  intro claim
  exact (by unfold L1193; decide : ¬ L1193 Bool m10) (claim Bool m10 (by unfold L2868; decide))
#print axioms c2868_1193_disprove

theorem c2868_4236_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2868 A op → L4236 A op) := by
  intro claim
  exact (by unfold L4236; decide : ¬ L4236 Bool m10) (claim Bool m10 (by unfold L2868; decide))
#print axioms c2868_4236_disprove

theorem c2868_2526_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2868 A op → L2526 A op) := by
  intro claim
  exact (by unfold L2526; decide : ¬ L2526 Bool m10) (claim Bool m10 (by unfold L2868; decide))
#print axioms c2868_2526_disprove

theorem c2868_4416_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2868 A op → L4416 A op) := by
  intro claim
  exact (by unfold L4416; decide : ¬ L4416 Bool m12) (claim Bool m12 (by unfold L2868; decide))
#print axioms c2868_4416_disprove
