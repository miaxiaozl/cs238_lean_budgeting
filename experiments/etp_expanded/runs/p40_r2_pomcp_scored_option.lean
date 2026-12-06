import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L657 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op z z) x)))
def L1810 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w x) u))
def L1847 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) (op x x))
def L1860 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) (op y x))
def L1875 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) (op z x))
def L2238 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x (op x (op x x))) x)
def L2524 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x z) z)) w)
def L2958 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) x) z)
def L4201 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) z) z)
def L4342 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op x (op z w))
def L4635 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x y) x) = (op (op y x) x)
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

theorem c1875_1860_prove : (∀ (A : Type) (op : A → A → A), L1875 A op → L1860 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c1875_1860_prove

theorem c1875_1847_prove : (∀ (A : Type) (op : A → A → A), L1875 A op → L1847 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c1875_1847_prove

theorem c1875_2958_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1875 A op → L2958 A op) := by
  intro claim
  exact (by unfold L2958; decide : ¬ L2958 Bool m1) (claim Bool m1 (by unfold L1875; decide))
#print axioms c1875_2958_disprove

theorem c1875_657_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1875 A op → L657 A op) := by
  intro claim
  exact (by unfold L657; decide : ¬ L657 Bool m1) (claim Bool m1 (by unfold L1875; decide))
#print axioms c1875_657_disprove

theorem c1875_1810_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1875 A op → L1810 A op) := by
  intro claim
  exact (by unfold L1810; decide : ¬ L1810 Bool m1) (claim Bool m1 (by unfold L1875; decide))
#print axioms c1875_1810_disprove

theorem c1875_2524_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1875 A op → L2524 A op) := by
  intro claim
  exact (by unfold L2524; decide : ¬ L2524 Bool m1) (claim Bool m1 (by unfold L1875; decide))
#print axioms c1875_2524_disprove

theorem c1875_2238_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1875 A op → L2238 A op) := by
  intro claim
  exact (by unfold L2238; decide : ¬ L2238 Bool m1) (claim Bool m1 (by unfold L1875; decide))
#print axioms c1875_2238_disprove

theorem c1875_4201_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1875 A op → L4201 A op) := by
  intro claim
  exact (by unfold L4201; decide : ¬ L4201 Bool m1) (claim Bool m1 (by unfold L1875; decide))
#print axioms c1875_4201_disprove

theorem c1875_4635_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1875 A op → L4635 A op) := by
  intro claim
  exact (by unfold L4635; decide : ¬ L4635 Bool m3) (claim Bool m3 (by unfold L1875; decide))
#print axioms c1875_4635_disprove

theorem c1875_4342_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1875 A op → L4342 A op) := by
  intro claim
  exact (by unfold L4342; decide : ¬ L4342 Bool m1) (claim Bool m1 (by unfold L1875; decide))
#print axioms c1875_4342_disprove
