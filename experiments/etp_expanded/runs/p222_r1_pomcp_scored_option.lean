import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L168 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op x z))
def L1351 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z x) x) z))
def L1859 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y y)) (op x z))
def L2312 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op z x))) z)
def L2801 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op y w)) z)
def L3112 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y x) y) x) x)
def L3201 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) y) z) x)
def L3210 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) z) x) x)
def L3761 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y y) (op y x))
def L3764 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) (op z x))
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

theorem c3201_3112_prove : (∀ (A : Type) (op : A → A → A), L3201 A op → L3112 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3201_3112_prove

theorem c3201_168_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3201 A op → L168 A op) := by
  intro claim
  exact (by unfold L168; decide : ¬ L168 Bool m6) (claim Bool m6 (by unfold L3201; decide))
#print axioms c3201_168_disprove

theorem c3201_3761_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3201 A op → L3761 A op) := by
  intro claim
  exact (by unfold L3761; decide : ¬ L3761 Bool m10) (claim Bool m10 (by unfold L3201; decide))
#print axioms c3201_3761_disprove

theorem c3201_1859_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3201 A op → L1859 A op) := by
  intro claim
  exact (by unfold L1859; decide : ¬ L1859 Bool m6) (claim Bool m6 (by unfold L3201; decide))
#print axioms c3201_1859_disprove

theorem c3201_2312_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3201 A op → L2312 A op) := by
  intro claim
  exact (by unfold L2312; decide : ¬ L2312 Bool m6) (claim Bool m6 (by unfold L3201; decide))
#print axioms c3201_2312_disprove

theorem c3201_2801_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3201 A op → L2801 A op) := by
  intro claim
  exact (by unfold L2801; decide : ¬ L2801 Bool m6) (claim Bool m6 (by unfold L3201; decide))
#print axioms c3201_2801_disprove

theorem c3201_3210_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3201 A op → L3210 A op) := by
  intro claim
  exact (by unfold L3210; decide : ¬ L3210 Bool m6) (claim Bool m6 (by unfold L3201; decide))
#print axioms c3201_3210_disprove

theorem c3201_1351_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3201 A op → L1351 A op) := by
  intro claim
  exact (by unfold L1351; decide : ¬ L1351 Bool m6) (claim Bool m6 (by unfold L3201; decide))
#print axioms c3201_1351_disprove

theorem c3201_3764_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3201 A op → L3764 A op) := by
  intro claim
  exact (by unfold L3764; decide : ¬ L3764 Bool m6) (claim Bool m6 (by unfold L3201; decide))
#print axioms c3201_3764_disprove
