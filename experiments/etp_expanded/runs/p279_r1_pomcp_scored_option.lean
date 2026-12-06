import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L11 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y y))
def L829 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) (op z y)))
def L1349 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z x) x) x))
def L1511 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z (op w y)))
def L1863 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y y)) (op z x))
def L2299 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op x z))) w)
def L2300 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x (op y x))) x)
def L2304 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x (op y y))) y)
def L2308 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op y z))) z)
def L4001 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op x w)) y)
def L4037 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op z w)) w)
def L4043 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w x)) u)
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

theorem c2308_2304_prove : (∀ (A : Type) (op : A → A → A), L2308 A op → L2304 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c2308_2304_prove

theorem c2308_2300_prove : (∀ (A : Type) (op : A → A → A), L2308 A op → L2300 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c2308_2300_prove

theorem c2308_1863_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2308 A op → L1863 A op) := by
  intro claim
  exact (by unfold L1863; decide : ¬ L1863 Bool m6) (claim Bool m6 (by unfold L2308; decide))
#print axioms c2308_1863_disprove

theorem c2308_1349_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2308 A op → L1349 A op) := by
  intro claim
  exact (by unfold L1349; decide : ¬ L1349 Bool m6) (claim Bool m6 (by unfold L2308; decide))
#print axioms c2308_1349_disprove

theorem c2308_4001_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2308 A op → L4001 A op) := by
  intro claim
  exact (by unfold L4001; decide : ¬ L4001 Bool m6) (claim Bool m6 (by unfold L2308; decide))
#print axioms c2308_4001_disprove

theorem c2308_829_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2308 A op → L829 A op) := by
  intro claim
  exact (by unfold L829; decide : ¬ L829 Bool m6) (claim Bool m6 (by unfold L2308; decide))
#print axioms c2308_829_disprove

theorem c2308_2299_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2308 A op → L2299 A op) := by
  intro claim
  exact (by unfold L2299; decide : ¬ L2299 Bool m6) (claim Bool m6 (by unfold L2308; decide))
#print axioms c2308_2299_disprove

theorem c2308_4043_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2308 A op → L4043 A op) := by
  intro claim
  exact (by unfold L4043; decide : ¬ L4043 Bool m6) (claim Bool m6 (by unfold L2308; decide))
#print axioms c2308_4043_disprove

theorem c2308_1511_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2308 A op → L1511 A op) := by
  intro claim
  exact (by unfold L1511; decide : ¬ L1511 Bool m6) (claim Bool m6 (by unfold L2308; decide))
#print axioms c2308_1511_disprove

theorem c2308_4037_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2308 A op → L4037 A op) := by
  intro claim
  exact (by unfold L4037; decide : ¬ L4037 Bool m6) (claim Bool m6 (by unfold L2308; decide))
#print axioms c2308_4037_disprove
