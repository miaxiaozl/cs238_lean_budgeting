import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L620 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op (op y x) y)))
def L725 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z x) z)))
def L1389 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z z) y) z))
def L1775 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op y x) w))
def L2651 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) (op y x)) z)
def L3670 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x y) (op z x))
def L3814 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z y) (op w x))
def L4200 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) z) y)
def L4209 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) x) y)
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

theorem c4200_2651_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4200 A op → L2651 A op) := by
  intro claim
  exact (by unfold L2651; decide : ¬ L2651 Bool m0) (claim Bool m0 (by unfold L4200; decide))
#print axioms c4200_2651_disprove

theorem c4200_1775_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4200 A op → L1775 A op) := by
  intro claim
  exact (by unfold L1775; decide : ¬ L1775 Bool m0) (claim Bool m0 (by unfold L4200; decide))
#print axioms c4200_1775_disprove

theorem c4200_4209_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4200 A op → L4209 A op) := by
  intro claim
  exact (by unfold L4209; decide : ¬ L4209 Bool m6) (claim Bool m6 (by unfold L4200; decide))
#print axioms c4200_4209_disprove

theorem c4200_620_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4200 A op → L620 A op) := by
  intro claim
  exact (by unfold L620; decide : ¬ L620 Bool m0) (claim Bool m0 (by unfold L4200; decide))
#print axioms c4200_620_disprove

theorem c4200_3814_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4200 A op → L3814 A op) := by
  intro claim
  exact (by unfold L3814; decide : ¬ L3814 Bool m5) (claim Bool m5 (by unfold L4200; decide))
#print axioms c4200_3814_disprove

theorem c4200_1389_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4200 A op → L1389 A op) := by
  intro claim
  exact (by unfold L1389; decide : ¬ L1389 Bool m0) (claim Bool m0 (by unfold L4200; decide))
#print axioms c4200_1389_disprove

theorem c4200_3670_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4200 A op → L3670 A op) := by
  intro claim
  exact (by unfold L3670; decide : ¬ L3670 Bool m5) (claim Bool m5 (by unfold L4200; decide))
#print axioms c4200_3670_disprove

theorem c4200_725_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4200 A op → L725 A op) := by
  intro claim
  exact (by unfold L725; decide : ¬ L725 Bool m0) (claim Bool m0 (by unfold L4200; decide))
#print axioms c4200_725_disprove
