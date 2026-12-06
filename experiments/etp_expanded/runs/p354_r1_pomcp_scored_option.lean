import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L72 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op x x)))
def L139 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) y))
def L264 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) y) y)
def L1083 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x (op y x)) y))
def L1579 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op z z)))
def L2858 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op x y)) z) x)
def L4232 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z z) y) w)
def L4507 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x x) y)
def L4620 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op z y) z)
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

theorem c4620_72_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4620 A op → L72 A op) := by
  intro claim
  exact (by unfold L72; decide : ¬ L72 Bool m0) (claim Bool m0 (by unfold L4620; decide))
#print axioms c4620_72_disprove

theorem c4620_2858_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4620 A op → L2858 A op) := by
  intro claim
  exact (by unfold L2858; decide : ¬ L2858 Bool m0) (claim Bool m0 (by unfold L4620; decide))
#print axioms c4620_2858_disprove

theorem c4620_264_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4620 A op → L264 A op) := by
  intro claim
  exact (by unfold L264; decide : ¬ L264 Bool m0) (claim Bool m0 (by unfold L4620; decide))
#print axioms c4620_264_disprove

theorem c4620_4507_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4620 A op → L4507 A op) := by
  intro claim
  exact (by unfold L4507; decide : ¬ L4507 Bool m4) (claim Bool m4 (by unfold L4620; decide))
#print axioms c4620_4507_disprove

theorem c4620_4232_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4620 A op → L4232 A op) := by
  intro claim
  exact (by unfold L4232; decide : ¬ L4232 Bool m4) (claim Bool m4 (by unfold L4620; decide))
#print axioms c4620_4232_disprove

theorem c4620_1083_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4620 A op → L1083 A op) := by
  intro claim
  exact (by unfold L1083; decide : ¬ L1083 Bool m0) (claim Bool m0 (by unfold L4620; decide))
#print axioms c4620_1083_disprove

theorem c4620_139_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4620 A op → L139 A op) := by
  intro claim
  exact (by unfold L139; decide : ¬ L139 Bool m0) (claim Bool m0 (by unfold L4620; decide))
#print axioms c4620_139_disprove

theorem c4620_1579_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4620 A op → L1579 A op) := by
  intro claim
  exact (by unfold L1579; decide : ¬ L1579 Bool m0) (claim Bool m0 (by unfold L4620; decide))
#print axioms c4620_1579_disprove
