import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L360 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x x) y)
def L377 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) x)
def L379 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x y) z)
def L515 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op y (op y z))))
def L580 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op z y))))
def L647 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op y z) z)))
def L1566 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op x (op w z)))
def L1793 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z y) x))
def L1966 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op z x))
def L3886 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op x z)) w)
def L4045 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w y)) y)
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

theorem c379_377_prove : (∀ (A : Type) (op : A → A → A), L379 A op → L377 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c379_377_prove

theorem c379_360_prove : (∀ (A : Type) (op : A → A → A), L379 A op → L360 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c379_360_prove

theorem c379_1793_disprove : ¬ (∀ (A : Type) (op : A → A → A), L379 A op → L1793 A op) := by
  intro claim
  exact (by unfold L1793; decide : ¬ L1793 Bool m0) (claim Bool m0 (by unfold L379; decide))
#print axioms c379_1793_disprove

theorem c379_1966_disprove : ¬ (∀ (A : Type) (op : A → A → A), L379 A op → L1966 A op) := by
  intro claim
  exact (by unfold L1966; decide : ¬ L1966 Bool m0) (claim Bool m0 (by unfold L379; decide))
#print axioms c379_1966_disprove

theorem c379_647_disprove : ¬ (∀ (A : Type) (op : A → A → A), L379 A op → L647 A op) := by
  intro claim
  exact (by unfold L647; decide : ¬ L647 Bool m0) (claim Bool m0 (by unfold L379; decide))
#print axioms c379_647_disprove

theorem c379_580_disprove : ¬ (∀ (A : Type) (op : A → A → A), L379 A op → L580 A op) := by
  intro claim
  exact (by unfold L580; decide : ¬ L580 Bool m0) (claim Bool m0 (by unfold L379; decide))
#print axioms c379_580_disprove

theorem c379_515_disprove : ¬ (∀ (A : Type) (op : A → A → A), L379 A op → L515 A op) := by
  intro claim
  exact (by unfold L515; decide : ¬ L515 Bool m0) (claim Bool m0 (by unfold L379; decide))
#print axioms c379_515_disprove

theorem c379_1566_disprove : ¬ (∀ (A : Type) (op : A → A → A), L379 A op → L1566 A op) := by
  intro claim
  exact (by unfold L1566; decide : ¬ L1566 Bool m0) (claim Bool m0 (by unfold L379; decide))
#print axioms c379_1566_disprove

theorem c379_3886_disprove : ¬ (∀ (A : Type) (op : A → A → A), L379 A op → L3886 A op) := by
  intro claim
  exact (by unfold L3886; decide : ¬ L3886 Bool m12) (claim Bool m12 (by unfold L379; decide))
#print axioms c379_3886_disprove

theorem c379_4045_disprove : ¬ (∀ (A : Type) (op : A → A → A), L379 A op → L4045 A op) := by
  intro claim
  exact (by unfold L4045; decide : ¬ L4045 Bool m12) (claim Bool m12 (by unfold L379; decide))
#print axioms c379_4045_disprove
