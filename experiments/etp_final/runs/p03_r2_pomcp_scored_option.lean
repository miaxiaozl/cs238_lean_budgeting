import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L1116 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op x z)) y))
def L1486 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op x (op z z)))
def L1647 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op (op x y) x))
def L1691 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op (op y x) x))
def L1731 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op (op y y) x))
def L1780 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y z) x))
def L2091 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) x) (op y y))
def L3443 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op z w)))
def L3590 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x z) x))
def L3645 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w z) z))
def L4543 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op z x) w)
def L4638 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op y z) x)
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

theorem c1780_1647_prove : (∀ (A : Type) (op : A → A → A), L1780 A op → L1647 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c1780_1647_prove

theorem c1780_1731_prove : (∀ (A : Type) (op : A → A → A), L1780 A op → L1731 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c1780_1731_prove

theorem c1780_1691_prove : (∀ (A : Type) (op : A → A → A), L1780 A op → L1691 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c1780_1691_prove

theorem c1780_3590_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1780 A op → L3590 A op) := by
  intro claim
  exact (by unfold L3590; decide : ¬ L3590 Bool m5) (claim Bool m5 (by unfold L1780; decide))
#print axioms c1780_3590_disprove

theorem c1780_3443_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1780 A op → L3443 A op) := by
  intro claim
  exact (by unfold L3443; decide : ¬ L3443 Bool m5) (claim Bool m5 (by unfold L1780; decide))
#print axioms c1780_3443_disprove

theorem c1780_3645_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1780 A op → L3645 A op) := by
  intro claim
  exact (by unfold L3645; decide : ¬ L3645 Bool m5) (claim Bool m5 (by unfold L1780; decide))
#print axioms c1780_3645_disprove

theorem c1780_4638_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1780 A op → L4638 A op) := by
  intro claim
  exact (by unfold L4638; decide : ¬ L4638 Bool m6) (claim Bool m6 (by unfold L1780; decide))
#print axioms c1780_4638_disprove

theorem c1780_1486_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1780 A op → L1486 A op) := by
  intro claim
  exact (by unfold L1486; decide : ¬ L1486 Bool m5) (claim Bool m5 (by unfold L1780; decide))
#print axioms c1780_1486_disprove

theorem c1780_1116_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1780 A op → L1116 A op) := by
  intro claim
  exact (by unfold L1116; decide : ¬ L1116 Bool m5) (claim Bool m5 (by unfold L1780; decide))
#print axioms c1780_1116_disprove

theorem c1780_2091_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1780 A op → L2091 A op) := by
  intro claim
  exact (by unfold L2091; decide : ¬ L2091 Bool m5) (claim Bool m5 (by unfold L1780; decide))
#print axioms c1780_2091_disprove

theorem c1780_4543_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1780 A op → L4543 A op) := by
  intro claim
  exact (by unfold L4543; decide : ¬ L4543 Bool m5) (claim Bool m5 (by unfold L1780; decide))
#print axioms c1780_4543_disprove
