import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L1403 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) x) w))
def L1500 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op x z)))
def L1587 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op x y)))
def L2584 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) x)) x)
def L3143 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) x) y) y)
def L3667 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) (op y x))
def L3740 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op z y))
def L3743 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) (op w x))
def L3744 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) (op w y))
def L3747 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op x z) (op w u))
def L3780 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) (op w x))
def L4035 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op z w)) y)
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

theorem c3744_3740_prove : (∀ (A : Type) (op : A → A → A), L3744 A op → L3740 A op) := by
  intro A op h x y z
  exact (h z x y z)
#print axioms c3744_3740_prove

theorem c3747_3740_prove : (∀ (A : Type) (op : A → A → A), L3747 A op → L3740 A op) := by
  intro A op h x y z
  exact (h y z x y z)
#print axioms c3747_3740_prove

theorem c3747_1403_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3747 A op → L1403 A op) := by
  intro claim
  exact (by unfold L1403; decide : ¬ L1403 Bool m0) (claim Bool m0 (by unfold L3747; decide))
#print axioms c3747_1403_disprove

theorem c3747_3780_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3747 A op → L3780 A op) := by
  intro claim
  exact (by unfold L3780; decide : ¬ L3780 Bool m12) (claim Bool m12 (by unfold L3747; decide))
#print axioms c3747_3780_disprove

theorem c3747_3667_prove : (∀ (A : Type) (op : A → A → A), L3747 A op → L3667 A op) := by
  intro A op h x y
  exact (h x y x x y)
#print axioms c3747_3667_prove

theorem c3747_1500_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3747 A op → L1500 A op) := by
  intro claim
  exact (by unfold L1500; decide : ¬ L1500 Bool m0) (claim Bool m0 (by unfold L3747; decide))
#print axioms c3747_1500_disprove

theorem c3747_3743_prove : (∀ (A : Type) (op : A → A → A), L3747 A op → L3743 A op) := by
  intro A op h w x y z
  exact (h x w x y z)
#print axioms c3747_3743_prove

theorem c3747_3744_prove : (∀ (A : Type) (op : A → A → A), L3747 A op → L3744 A op) := by
  intro A op h w x y z
  exact (h y w x y z)
#print axioms c3747_3744_prove

theorem c3743_3740_prove : (∀ (A : Type) (op : A → A → A), L3743 A op → L3740 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op (op v0 v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v2))) (derived1 (op v0 v2) (op v0 v0) v3))
  exact (derived8 x y z (op z y))
#print axioms c3743_3740_prove

theorem c3747_2584_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3747 A op → L2584 A op) := by
  intro claim
  exact (by unfold L2584; decide : ¬ L2584 Bool m0) (claim Bool m0 (by unfold L3747; decide))
#print axioms c3747_2584_disprove

theorem c3747_4035_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3747 A op → L4035 A op) := by
  intro claim
  exact (by unfold L4035; decide : ¬ L4035 Bool m12) (claim Bool m12 (by unfold L3747; decide))
#print axioms c3747_4035_disprove

theorem c3747_3143_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3747 A op → L3143 A op) := by
  intro claim
  exact (by unfold L3143; decide : ¬ L3143 Bool m0) (claim Bool m0 (by unfold L3747; decide))
#print axioms c3747_3143_disprove

theorem c3747_1587_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3747 A op → L1587 A op) := by
  intro claim
  exact (by unfold L1587; decide : ¬ L1587 Bool m0) (claim Bool m0 (by unfold L3747; decide))
#print axioms c3747_1587_disprove
