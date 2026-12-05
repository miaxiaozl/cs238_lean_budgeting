import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L153 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y x))
def L154 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y y))
def L1103 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op z z)) w))
def L1553 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x (op x y)))
def L1637 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op (op y y) x))
def L1753 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z w) w))
def L1795 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z y) z))
def L2682 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) (op z x)) w)
def L2770 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x x)) x)
def L4262 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) u) x)
def L4462 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z z) z)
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

theorem c2682_2770_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2682 A op → L2770 A op) := by
  intro claim
  exact (by unfold L2770; decide : ¬ L2770 Bool m12) (claim Bool m12 (by unfold L2682; decide))
#print axioms c2682_2770_disprove

theorem c2682_1103_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2682 A op → L1103 A op) := by
  intro claim
  exact (by unfold L1103; decide : ¬ L1103 Bool m12) (claim Bool m12 (by unfold L2682; decide))
#print axioms c2682_1103_disprove

theorem c2682_4262_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2682 A op → L4262 A op) := by
  intro claim
  exact (by unfold L4262; decide : ¬ L4262 Bool m12) (claim Bool m12 (by unfold L2682; decide))
#print axioms c2682_4262_disprove

theorem c2682_1795_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2682 A op → L1795 A op) := by
  intro claim
  exact (by unfold L1795; decide : ¬ L1795 Bool m12) (claim Bool m12 (by unfold L2682; decide))
#print axioms c2682_1795_disprove

theorem c2682_1553_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2682 A op → L1553 A op) := by
  intro claim
  exact (by unfold L1553; decide : ¬ L1553 Bool m12) (claim Bool m12 (by unfold L2682; decide))
#print axioms c2682_1553_disprove

theorem c2682_1753_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2682 A op → L1753 A op) := by
  intro claim
  exact (by unfold L1753; decide : ¬ L1753 Bool m12) (claim Bool m12 (by unfold L2682; decide))
#print axioms c2682_1753_disprove

theorem c27_1637_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1637 A op) := by
  intro A op h x y
  exact (h x x (op (op y y) x))
#print axioms c27_1637_prove

theorem c2682_4462_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2682 A op → L4462 A op) := by
  intro claim
  exact (by unfold L4462; decide : ¬ L4462 Bool m12) (claim Bool m12 (by unfold L2682; decide))
#print axioms c2682_4462_disprove

theorem c154_1637_prove : (∀ (A : Type) (op : A → A → A), L154 A op → L1637 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 v1)))) (Eq.symm (h v0 (op v1 v1))))
  exact (Eq.symm (derived1 x (op (op y y) x)))
#print axioms c154_1637_prove

theorem c153_1637_prove : (∀ (A : Type) (op : A → A → A), L153 A op → L1637 A op) := by
  intro A op h x y
  exact (h x (op y y))
#print axioms c153_1637_prove
