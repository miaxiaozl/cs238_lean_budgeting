import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L110 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) x))
def L1153 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op x y)) w))
def L1178 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op y w)) w))
def L1261 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y z) x) w))
def L2309 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op y z))) w)
def L2732 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y x) (op z w)) u)
def L3184 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) x) z) x)
def L3334 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op z y)))
def L3427 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z (op w z)))
def L4366 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op y (op w x))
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

theorem c1261_110_prove : (∀ (A : Type) (op : A → A → A), L1261 A op → L110 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op v0 (op (op v1 v2) v0)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 (op (op v1 v2) v0) v0 v0)))) (Eq.symm (h (op (op (op v0 v0) (op (op v1 v2) v0)) v0) v0 v1 v2)))
  exact (Eq.symm (derived2 x y z))
#print axioms c1261_110_prove

theorem c1261_2309_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1261 A op → L2309 A op) := by
  intro claim
  exact (by unfold L2309; decide : ¬ L2309 Bool m4) (claim Bool m4 (by unfold L1261; decide))
#print axioms c1261_2309_disprove

theorem c1261_3184_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1261 A op → L3184 A op) := by
  intro claim
  exact (by unfold L3184; decide : ¬ L3184 Bool m4) (claim Bool m4 (by unfold L1261; decide))
#print axioms c1261_3184_disprove

theorem c1261_3427_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1261 A op → L3427 A op) := by
  intro claim
  exact (by unfold L3427; decide : ¬ L3427 Bool m4) (claim Bool m4 (by unfold L1261; decide))
#print axioms c1261_3427_disprove

theorem c1261_1153_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1261 A op → L1153 A op) := by
  intro claim
  exact (by unfold L1153; decide : ¬ L1153 Bool m4) (claim Bool m4 (by unfold L1261; decide))
#print axioms c1261_1153_disprove

theorem c1261_1178_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1261 A op → L1178 A op) := by
  intro claim
  exact (by unfold L1178; decide : ¬ L1178 Bool m4) (claim Bool m4 (by unfold L1261; decide))
#print axioms c1261_1178_disprove

theorem c1261_2732_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1261 A op → L2732 A op) := by
  intro claim
  exact (by unfold L2732; decide : ¬ L2732 Bool m4) (claim Bool m4 (by unfold L1261; decide))
#print axioms c1261_2732_disprove

theorem c1261_4366_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1261 A op → L4366 A op) := by
  intro claim
  exact (by unfold L4366; decide : ¬ L4366 Bool m4) (claim Bool m4 (by unfold L1261; decide))
#print axioms c1261_4366_disprove

theorem c1261_3334_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1261 A op → L3334 A op) := by
  intro claim
  exact (by unfold L3334; decide : ¬ L3334 Bool m4) (claim Bool m4 (by unfold L1261; decide))
#print axioms c1261_3334_disprove
