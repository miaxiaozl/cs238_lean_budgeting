import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L43 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y x)
def L395 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) y)
def L472 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op x (op z w))))
def L542 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op y y))))
def L760 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op y x) w)))
def L1009 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op w x)))
def L2720 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op z y)) x)
def L4013 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y z)) x)
def L4247 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) y) x)
def L4380 (A : Type) (op : A → A → A) := ∀ x : A, (op x (op x x)) = (op (op x x) x)
def L4482 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op (op y y) x)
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

theorem c4482_4013_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4482 A op → L4013 A op) := by
  intro claim
  exact (by unfold L4013; decide : ¬ L4013 Bool m1) (claim Bool m1 (by unfold L4482; decide))
#print axioms c4482_4013_disprove

theorem c4482_4380_prove : (∀ (A : Type) (op : A → A → A), L4482 A op → L4380 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c4482_4380_prove

theorem c4482_1009_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4482 A op → L1009 A op) := by
  intro claim
  exact (by unfold L1009; decide : ¬ L1009 Bool m0) (claim Bool m0 (by unfold L4482; decide))
#print axioms c4482_1009_disprove

theorem c4482_2720_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4482 A op → L2720 A op) := by
  intro claim
  exact (by unfold L2720; decide : ¬ L2720 Bool m0) (claim Bool m0 (by unfold L4482; decide))
#print axioms c4482_2720_disprove

theorem c4482_395_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4482 A op → L395 A op) := by
  intro claim
  exact (by unfold L395; decide : ¬ L395 Bool m1) (claim Bool m1 (by unfold L4482; decide))
#print axioms c4482_395_disprove

theorem c4482_760_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4482 A op → L760 A op) := by
  intro claim
  exact (by unfold L760; decide : ¬ L760 Bool m0) (claim Bool m0 (by unfold L4482; decide))
#print axioms c4482_760_disprove

theorem c4482_472_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4482 A op → L472 A op) := by
  intro claim
  exact (by unfold L472; decide : ¬ L472 Bool m0) (claim Bool m0 (by unfold L4482; decide))
#print axioms c4482_472_disprove

theorem c4482_542_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4482 A op → L542 A op) := by
  intro claim
  exact (by unfold L542; decide : ¬ L542 Bool m0) (claim Bool m0 (by unfold L4482; decide))
#print axioms c4482_542_disprove

theorem c4482_4247_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4482 A op → L4247 A op) := by
  intro claim
  exact (by unfold L4247; decide : ¬ L4247 Bool m1) (claim Bool m1 (by unfold L4482; decide))
#print axioms c4482_4247_disprove
