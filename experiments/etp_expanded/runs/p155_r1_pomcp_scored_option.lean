import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L352 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z z))
def L404 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) z)
def L575 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op y x))))
def L1346 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op y z) w) z))
def L1476 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op z (op w w)))
def L1873 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) (op y z))
def L1907 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x z)) (op x w))
def L2415 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w x))) x)
def L2883 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) x) y)
def L3626 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z z) z))
def L3956 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op x y)) z)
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

theorem c3956_1907_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3956 A op → L1907 A op) := by
  intro claim
  exact (by unfold L1907; decide : ¬ L1907 Bool m0) (claim Bool m0 (by unfold L3956; decide))
#print axioms c3956_1907_disprove

theorem c3956_404_prove : (∀ (A : Type) (op : A → A → A), L3956 A op → L404 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v3 (op v1 (op v0 v1))) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v0 v1 (op v3 (op v1 (op v0 v1))))))) (Eq.symm (h v3 (op v1 (op v0 v1)) v2)))
  have derived7 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 (op v3 (op v2 v3))))) (Eq.symm (derived1 v2 v3 v4 (op v1 (op v0 v1)))))
  exact (derived7 x y z z z)
#print axioms c3956_404_prove

theorem c404_3626_prove : (∀ (A : Type) (op : A → A → A), L404 A op → L3626 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y z (op (op z z) z))
#print axioms c404_3626_prove

theorem c3956_3626_prove : (∀ (A : Type) (op : A → A → A), L3956 A op → L3626 A op) := fun A op h => c404_3626_prove A op (c3956_404_prove A op h)
#print axioms c3956_3626_prove

theorem c41_3626_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3626 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op z z) z))
#print axioms c41_3626_prove

theorem c3956_575_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3956 A op → L575 A op) := by
  intro claim
  exact (by unfold L575; decide : ¬ L575 Bool m0) (claim Bool m0 (by unfold L3956; decide))
#print axioms c3956_575_disprove

theorem c352_3626_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3626 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y z (op (op z z) z))
#print axioms c352_3626_prove

theorem c3956_1346_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3956 A op → L1346 A op) := by
  intro claim
  exact (by unfold L1346; decide : ¬ L1346 Bool m0) (claim Bool m0 (by unfold L3956; decide))
#print axioms c3956_1346_disprove

theorem c3956_1873_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3956 A op → L1873 A op) := by
  intro claim
  exact (by unfold L1873; decide : ¬ L1873 Bool m0) (claim Bool m0 (by unfold L3956; decide))
#print axioms c3956_1873_disprove

theorem c3956_2883_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3956 A op → L2883 A op) := by
  intro claim
  exact (by unfold L2883; decide : ¬ L2883 Bool m0) (claim Bool m0 (by unfold L3956; decide))
#print axioms c3956_2883_disprove

theorem c3956_1476_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3956 A op → L1476 A op) := by
  intro claim
  exact (by unfold L1476; decide : ¬ L1476 Bool m0) (claim Bool m0 (by unfold L3956; decide))
#print axioms c3956_1476_disprove

theorem c3956_2415_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3956 A op → L2415 A op) := by
  intro claim
  exact (by unfold L2415; decide : ¬ L2415 Bool m0) (claim Bool m0 (by unfold L3956; decide))
#print axioms c3956_2415_disprove
