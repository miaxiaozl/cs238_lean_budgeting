import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L16 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y x))
def L120 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) x))
def L226 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) z)
def L616 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op (op x y) x)))
def L709 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op x z) x)))
def L1402 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) x) z))
def L2544 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op y y) y)) y)
def L2593 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) z)) y)
def L3124 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) x) z)
def L3324 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op y (op z w)))
def L3407 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y (op z w)))
def L4357 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op x (op y w))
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

theorem c709_616_prove : (∀ (A : Type) (op : A → A → A), L709 A op → L616 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c709_616_prove

theorem c709_2593_disprove : ¬ (∀ (A : Type) (op : A → A → A), L709 A op → L2593 A op) := by
  intro claim
  exact (by unfold L2593; decide : ¬ L2593 Bool m10) (claim Bool m10 (by unfold L709; decide))
#print axioms c709_2593_disprove

theorem c709_4357_disprove : ¬ (∀ (A : Type) (op : A → A → A), L709 A op → L4357 A op) := by
  intro claim
  exact (by unfold L4357; decide : ¬ L4357 Bool m10) (claim Bool m10 (by unfold L709; decide))
#print axioms c709_4357_disprove

theorem c709_3324_disprove : ¬ (∀ (A : Type) (op : A → A → A), L709 A op → L3324 A op) := by
  intro claim
  exact (by unfold L3324; decide : ¬ L3324 Bool m10) (claim Bool m10 (by unfold L709; decide))
#print axioms c709_3324_disprove

theorem c709_226_disprove : ¬ (∀ (A : Type) (op : A → A → A), L709 A op → L226 A op) := by
  intro claim
  exact (by unfold L226; decide : ¬ L226 Bool m10) (claim Bool m10 (by unfold L709; decide))
#print axioms c709_226_disprove

theorem c709_1402_disprove : ¬ (∀ (A : Type) (op : A → A → A), L709 A op → L1402 A op) := by
  intro claim
  exact (by unfold L1402; decide : ¬ L1402 Bool m10) (claim Bool m10 (by unfold L709; decide))
#print axioms c709_1402_disprove

theorem c709_2544_disprove : ¬ (∀ (A : Type) (op : A → A → A), L709 A op → L2544 A op) := by
  intro claim
  exact (by unfold L2544; decide : ¬ L2544 Bool m10) (claim Bool m10 (by unfold L709; decide))
#print axioms c709_2544_disprove

theorem c709_3407_disprove : ¬ (∀ (A : Type) (op : A → A → A), L709 A op → L3407 A op) := by
  intro claim
  exact (by unfold L3407; decide : ¬ L3407 Bool m10) (claim Bool m10 (by unfold L709; decide))
#print axioms c709_3407_disprove

theorem c709_3124_disprove : ¬ (∀ (A : Type) (op : A → A → A), L709 A op → L3124 A op) := by
  intro claim
  exact (by unfold L3124; decide : ¬ L3124 Bool m10) (claim Bool m10 (by unfold L709; decide))
#print axioms c709_3124_disprove
