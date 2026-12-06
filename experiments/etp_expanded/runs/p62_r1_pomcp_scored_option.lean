import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L685 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op y z) w)))
def L1284 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op x x) z) w))
def L1305 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x z) z) z))
def L2258 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op x y))) z)
def L2297 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op x z))) y)
def L2508 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x y) y)) z)
def L4092 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y y) x) z)
def L4349 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op z (op x w))
def L4659 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op y x) z)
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

theorem c4092_2297_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4092 A op → L2297 A op) := by
  intro claim
  exact (by unfold L2297; decide : ¬ L2297 Bool m0) (claim Bool m0 (by unfold L4092; decide))
#print axioms c4092_2297_disprove

theorem c4092_2258_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4092 A op → L2258 A op) := by
  intro claim
  exact (by unfold L2258; decide : ¬ L2258 Bool m0) (claim Bool m0 (by unfold L4092; decide))
#print axioms c4092_2258_disprove

theorem c4092_2508_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4092 A op → L2508 A op) := by
  intro claim
  exact (by unfold L2508; decide : ¬ L2508 Bool m0) (claim Bool m0 (by unfold L4092; decide))
#print axioms c4092_2508_disprove

theorem c4092_685_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4092 A op → L685 A op) := by
  intro claim
  exact (by unfold L685; decide : ¬ L685 Bool m0) (claim Bool m0 (by unfold L4092; decide))
#print axioms c4092_685_disprove

theorem c4092_1284_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4092 A op → L1284 A op) := by
  intro claim
  exact (by unfold L1284; decide : ¬ L1284 Bool m0) (claim Bool m0 (by unfold L4092; decide))
#print axioms c4092_1284_disprove

theorem c4092_1305_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4092 A op → L1305 A op) := by
  intro claim
  exact (by unfold L1305; decide : ¬ L1305 Bool m0) (claim Bool m0 (by unfold L4092; decide))
#print axioms c4092_1305_disprove

theorem c4092_4349_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4092 A op → L4349 A op) := by
  intro claim
  exact (by unfold L4349; decide : ¬ L4349 Bool m4) (claim Bool m4 (by unfold L4092; decide))
#print axioms c4092_4349_disprove

theorem c4092_4659_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4092 A op → L4659 A op) := by
  intro claim
  exact (by unfold L4659; decide : ¬ L4659 Bool m4) (claim Bool m4 (by unfold L4092; decide))
#print axioms c4092_4659_disprove
