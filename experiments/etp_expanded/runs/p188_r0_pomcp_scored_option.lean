import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L116 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x x) z))
def L585 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op z (op w z))))
def L1010 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op w y)))
def L1187 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op z y)) w))
def L1206 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w y)) u))
def L1864 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y y)) (op z y))
def L1957 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op y z)) (op w u))
def L4249 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) y) z)
def L4273 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op y (op x y))
def L4314 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op x (op y y))
def L4331 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op z (op y y))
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

theorem c4331_4273_prove : (∀ (A : Type) (op : A → A → A), L4331 A op → L4273 A op) := by
  intro A op h x y
  exact (Eq.symm (h y x x))
#print axioms c4331_4273_prove

theorem c4331_1187_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4331 A op → L1187 A op) := by
  intro claim
  exact (by unfold L1187; decide : ¬ L1187 Bool m0) (claim Bool m0 (by unfold L4331; decide))
#print axioms c4331_1187_disprove

theorem c4331_4314_prove : (∀ (A : Type) (op : A → A → A), L4331 A op → L4314 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c4331_4314_prove

theorem c4331_1957_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4331 A op → L1957 A op) := by
  intro claim
  exact (by unfold L1957; decide : ¬ L1957 Bool m0) (claim Bool m0 (by unfold L4331; decide))
#print axioms c4331_1957_disprove

theorem c4331_1206_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4331 A op → L1206 A op) := by
  intro claim
  exact (by unfold L1206; decide : ¬ L1206 Bool m0) (claim Bool m0 (by unfold L4331; decide))
#print axioms c4331_1206_disprove

theorem c4331_116_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4331 A op → L116 A op) := by
  intro claim
  exact (by unfold L116; decide : ¬ L116 Bool m0) (claim Bool m0 (by unfold L4331; decide))
#print axioms c4331_116_disprove

theorem c4331_585_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4331 A op → L585 A op) := by
  intro claim
  exact (by unfold L585; decide : ¬ L585 Bool m0) (claim Bool m0 (by unfold L4331; decide))
#print axioms c4331_585_disprove

theorem c4331_1010_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4331 A op → L1010 A op) := by
  intro claim
  exact (by unfold L1010; decide : ¬ L1010 Bool m0) (claim Bool m0 (by unfold L4331; decide))
#print axioms c4331_1010_disprove

theorem c4331_4249_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4331 A op → L4249 A op) := by
  intro claim
  exact (by unfold L4249; decide : ¬ L4249 Bool m2) (claim Bool m2 (by unfold L4331; decide))
#print axioms c4331_4249_disprove

theorem c4331_1864_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4331 A op → L1864 A op) := by
  intro claim
  exact (by unfold L1864; decide : ¬ L1864 Bool m0) (claim Bool m0 (by unfold L4331; decide))
#print axioms c4331_1864_disprove
