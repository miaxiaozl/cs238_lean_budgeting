import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L121 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) y))
def L979 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) (op x z)))
def L1286 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x y) x) y))
def L1949 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op z x))
def L2738 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op x y)) z)
def L3212 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) z) x) z)
def L3265 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op y (op z y)))
def L3962 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op y x)) y)
def L4608 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) y) = (op (op y y) x)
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

theorem c3962_1286_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3962 A op → L1286 A op) := by
  intro claim
  exact (by unfold L1286; decide : ¬ L1286 Bool m0) (claim Bool m0 (by unfold L3962; decide))
#print axioms c3962_1286_disprove

theorem c3962_3212_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3962 A op → L3212 A op) := by
  intro claim
  exact (by unfold L3212; decide : ¬ L3212 Bool m0) (claim Bool m0 (by unfold L3962; decide))
#print axioms c3962_3212_disprove

theorem c3962_1949_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3962 A op → L1949 A op) := by
  intro claim
  exact (by unfold L1949; decide : ¬ L1949 Bool m0) (claim Bool m0 (by unfold L3962; decide))
#print axioms c3962_1949_disprove

theorem c3962_3265_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3962 A op → L3265 A op) := by
  intro claim
  exact (by unfold L3265; decide : ¬ L3265 Bool m1) (claim Bool m1 (by unfold L3962; decide))
#print axioms c3962_3265_disprove

theorem c3962_121_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3962 A op → L121 A op) := by
  intro claim
  exact (by unfold L121; decide : ¬ L121 Bool m0) (claim Bool m0 (by unfold L3962; decide))
#print axioms c3962_121_disprove

theorem c3962_979_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3962 A op → L979 A op) := by
  intro claim
  exact (by unfold L979; decide : ¬ L979 Bool m0) (claim Bool m0 (by unfold L3962; decide))
#print axioms c3962_979_disprove

theorem c3962_2738_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3962 A op → L2738 A op) := by
  intro claim
  exact (by unfold L2738; decide : ¬ L2738 Bool m0) (claim Bool m0 (by unfold L3962; decide))
#print axioms c3962_2738_disprove

theorem c3962_4608_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3962 A op → L4608 A op) := by
  intro claim
  exact (by unfold L4608; decide : ¬ L4608 Bool m1) (claim Bool m1 (by unfold L3962; decide))
#print axioms c3962_4608_disprove
