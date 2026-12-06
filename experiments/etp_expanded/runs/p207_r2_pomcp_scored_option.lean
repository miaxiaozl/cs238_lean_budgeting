import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L48 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op x y)))
def L1373 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z y) y) w))
def L1495 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op y (op z y)))
def L1627 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op u u)))
def L1686 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op x y) z))
def L2156 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) z) (op w x))
def L2470 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y y) y)) y)
def L2485 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y z) z)) y)
def L3710 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x x) = (op (op y z) (op w u))
def L4387 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op (op y x) z)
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

theorem c48_4387_disprove : ¬ (∀ (A : Type) (op : A → A → A), L48 A op → L4387 A op) := by
  intro claim
  exact (by unfold L4387; decide : ¬ L4387 Bool m12) (claim Bool m12 (by unfold L48; decide))
#print axioms c48_4387_disprove

theorem c48_2156_disprove : ¬ (∀ (A : Type) (op : A → A → A), L48 A op → L2156 A op) := by
  intro claim
  exact (by unfold L2156; decide : ¬ L2156 Bool m12) (claim Bool m12 (by unfold L48; decide))
#print axioms c48_2156_disprove

theorem c48_1686_disprove : ¬ (∀ (A : Type) (op : A → A → A), L48 A op → L1686 A op) := by
  intro claim
  exact (by unfold L1686; decide : ¬ L1686 Bool m12) (claim Bool m12 (by unfold L48; decide))
#print axioms c48_1686_disprove

theorem c48_3710_disprove : ¬ (∀ (A : Type) (op : A → A → A), L48 A op → L3710 A op) := by
  intro claim
  exact (by unfold L3710; decide : ¬ L3710 Bool m12) (claim Bool m12 (by unfold L48; decide))
#print axioms c48_3710_disprove

theorem c48_1627_disprove : ¬ (∀ (A : Type) (op : A → A → A), L48 A op → L1627 A op) := by
  intro claim
  exact (by unfold L1627; decide : ¬ L1627 Bool m12) (claim Bool m12 (by unfold L48; decide))
#print axioms c48_1627_disprove

theorem c48_1373_disprove : ¬ (∀ (A : Type) (op : A → A → A), L48 A op → L1373 A op) := by
  intro claim
  exact (by unfold L1373; decide : ¬ L1373 Bool m12) (claim Bool m12 (by unfold L48; decide))
#print axioms c48_1373_disprove

theorem c4_2485_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2485 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (Eq.symm (h x (op (op y z) z))))) (Eq.symm (h x y)))))
#print axioms c4_2485_prove

theorem c48_1495_disprove : ¬ (∀ (A : Type) (op : A → A → A), L48 A op → L1495 A op) := by
  intro claim
  exact (by unfold L1495; decide : ¬ L1495 Bool m12) (claim Bool m12 (by unfold L48; decide))
#print axioms c48_1495_disprove

theorem c27_2485_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L2485 A op) := by
  intro A op h x y z
  exact (h x (op (op y z) z) y)
#print axioms c27_2485_prove
