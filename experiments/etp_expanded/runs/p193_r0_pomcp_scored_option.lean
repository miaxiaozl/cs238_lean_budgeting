import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L16 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y x))
def L149 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) w))
def L521 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op x y))))
def L860 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op z x)))
def L1171 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y z)) x))
def L3773 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op y y))
def L3853 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op w z))
def L4185 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op y z) z) w)
def L4424 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op z z) y)
def L4582 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, (op x (op y z)) = (op (op w u) v)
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

theorem c1171_521_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1171 A op → L521 A op) := by
  intro claim
  exact (by unfold L521; decide : ¬ L521 Bool m5) (claim Bool m5 (by unfold L1171; decide))
#print axioms c1171_521_disprove

theorem c1171_149_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1171 A op → L149 A op) := by
  intro claim
  exact (by unfold L149; decide : ¬ L149 Bool m5) (claim Bool m5 (by unfold L1171; decide))
#print axioms c1171_149_disprove

theorem c1171_3773_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1171 A op → L3773 A op) := by
  intro claim
  exact (by unfold L3773; decide : ¬ L3773 Bool m5) (claim Bool m5 (by unfold L1171; decide))
#print axioms c1171_3773_disprove

theorem c1171_860_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1171 A op → L860 A op) := by
  intro claim
  exact (by unfold L860; decide : ¬ L860 Bool m5) (claim Bool m5 (by unfold L1171; decide))
#print axioms c1171_860_disprove

theorem c1171_4582_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1171 A op → L4582 A op) := by
  intro claim
  exact (by unfold L4582; decide : ¬ L4582 Bool m5) (claim Bool m5 (by unfold L1171; decide))
#print axioms c1171_4582_disprove

theorem c1171_3853_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1171 A op → L3853 A op) := by
  intro claim
  exact (by unfold L3853; decide : ¬ L3853 Bool m5) (claim Bool m5 (by unfold L1171; decide))
#print axioms c1171_3853_disprove

theorem c1171_4424_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1171 A op → L4424 A op) := by
  intro claim
  exact (by unfold L4424; decide : ¬ L4424 Bool m5) (claim Bool m5 (by unfold L1171; decide))
#print axioms c1171_4424_disprove

theorem c1171_4185_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1171 A op → L4185 A op) := by
  intro claim
  exact (by unfold L4185; decide : ¬ L4185 Bool m5) (claim Bool m5 (by unfold L1171; decide))
#print axioms c1171_4185_disprove
