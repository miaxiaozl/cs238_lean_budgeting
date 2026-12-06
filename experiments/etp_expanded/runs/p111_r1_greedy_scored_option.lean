import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L66 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op y y)))
def L1602 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op z (op w u)))
def L1662 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op y z) z))
def L1780 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y z) x))
def L1816 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w z) x))
def L1894 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x y)) (op x x))
def L2414 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op z w))) u)
def L2564 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y z) w)) z)
def L3381 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x (op x z)))
def L3738 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) (op y w))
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

theorem c1894_2414_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1894 A op → L2414 A op) := by
  intro claim
  exact (by unfold L2414; decide : ¬ L2414 Bool m5) (claim Bool m5 (by unfold L1894; decide))
#print axioms c1894_2414_disprove

theorem c1894_3738_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1894 A op → L3738 A op) := by
  intro claim
  exact (by unfold L3738; decide : ¬ L3738 Bool m5) (claim Bool m5 (by unfold L1894; decide))
#print axioms c1894_3738_disprove

theorem c1894_66_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1894 A op → L66 A op) := by
  intro claim
  exact (by unfold L66; decide : ¬ L66 Bool m5) (claim Bool m5 (by unfold L1894; decide))
#print axioms c1894_66_disprove

theorem c1894_1816_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1894 A op → L1816 A op) := by
  intro claim
  exact (by unfold L1816; decide : ¬ L1816 Bool m6) (claim Bool m6 (by unfold L1894; decide))
#print axioms c1894_1816_disprove

theorem c1894_3381_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1894 A op → L3381 A op) := by
  intro claim
  exact (by unfold L3381; decide : ¬ L3381 Bool m5) (claim Bool m5 (by unfold L1894; decide))
#print axioms c1894_3381_disprove

theorem c1894_1602_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1894 A op → L1602 A op) := by
  intro claim
  exact (by unfold L1602; decide : ¬ L1602 Bool m5) (claim Bool m5 (by unfold L1894; decide))
#print axioms c1894_1602_disprove

theorem c1894_2564_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1894 A op → L2564 A op) := by
  intro claim
  exact (by unfold L2564; decide : ¬ L2564 Bool m5) (claim Bool m5 (by unfold L1894; decide))
#print axioms c1894_2564_disprove

theorem c1894_1662_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1894 A op → L1662 A op) := by
  intro claim
  exact (by unfold L1662; decide : ¬ L1662 Bool m5) (claim Bool m5 (by unfold L1894; decide))
#print axioms c1894_1662_disprove
