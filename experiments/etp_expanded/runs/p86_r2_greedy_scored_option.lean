import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L56 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op y y)))
def L310 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y y))
def L561 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y (op y w))))
def L1574 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op y y)))
def L2422 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w y))) z)
def L2499 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x x) z)) x)
def L2806 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op z x)) z)
def L3668 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) (op y y))
def L4503 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op z w) z)
def L4616 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op z x) z)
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

theorem c3668_56_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3668 A op → L56 A op) := by
  intro claim
  exact (by unfold L56; decide : ¬ L56 Bool m0) (claim Bool m0 (by unfold L3668; decide))
#print axioms c3668_56_disprove

theorem c3668_2806_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3668 A op → L2806 A op) := by
  intro claim
  exact (by unfold L2806; decide : ¬ L2806 Bool m0) (claim Bool m0 (by unfold L3668; decide))
#print axioms c3668_2806_disprove

theorem c3668_1574_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3668 A op → L1574 A op) := by
  intro claim
  exact (by unfold L1574; decide : ¬ L1574 Bool m0) (claim Bool m0 (by unfold L3668; decide))
#print axioms c3668_1574_disprove

theorem c3668_4503_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3668 A op → L4503 A op) := by
  intro claim
  exact (by unfold L4503; decide : ¬ L4503 Bool m2) (claim Bool m2 (by unfold L3668; decide))
#print axioms c3668_4503_disprove

theorem c3668_561_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3668 A op → L561 A op) := by
  intro claim
  exact (by unfold L561; decide : ¬ L561 Bool m0) (claim Bool m0 (by unfold L3668; decide))
#print axioms c3668_561_disprove

theorem c3668_4616_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3668 A op → L4616 A op) := by
  intro claim
  exact (by unfold L4616; decide : ¬ L4616 Bool m2) (claim Bool m2 (by unfold L3668; decide))
#print axioms c3668_4616_disprove

theorem c3668_2422_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3668 A op → L2422 A op) := by
  intro claim
  exact (by unfold L2422; decide : ¬ L2422 Bool m0) (claim Bool m0 (by unfold L3668; decide))
#print axioms c3668_2422_disprove

theorem c3668_2499_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3668 A op → L2499 A op) := by
  intro claim
  exact (by unfold L2499; decide : ¬ L2499 Bool m0) (claim Bool m0 (by unfold L3668; decide))
#print axioms c3668_2499_disprove
