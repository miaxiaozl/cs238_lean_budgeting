import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L326 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y y))
def L957 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z x) (op w z)))
def L1030 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x (op y y)) z))
def L1510 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z (op w x)))
def L1625 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op u z)))
def L2170 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) (op z y))
def L2363 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op y (op z w))) u)
def L3309 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op x (op y y)))
def L3633 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w x) x))
def L4504 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op z w) w)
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

theorem c1510_3633_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1510 A op → L3633 A op) := by
  intro claim
  exact (by unfold L3633; decide : ¬ L3633 Bool m10) (claim Bool m10 (by unfold L1510; decide))
#print axioms c1510_3633_disprove

theorem c1510_2363_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1510 A op → L2363 A op) := by
  intro claim
  exact (by unfold L2363; decide : ¬ L2363 Bool m10) (claim Bool m10 (by unfold L1510; decide))
#print axioms c1510_2363_disprove

theorem c1510_1030_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1510 A op → L1030 A op) := by
  intro claim
  exact (by unfold L1030; decide : ¬ L1030 Bool m10) (claim Bool m10 (by unfold L1510; decide))
#print axioms c1510_1030_disprove

theorem c1510_957_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1510 A op → L957 A op) := by
  intro claim
  exact (by unfold L957; decide : ¬ L957 Bool m10) (claim Bool m10 (by unfold L1510; decide))
#print axioms c1510_957_disprove

theorem c1510_1625_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1510 A op → L1625 A op) := by
  intro claim
  exact (by unfold L1625; decide : ¬ L1625 Bool m10) (claim Bool m10 (by unfold L1510; decide))
#print axioms c1510_1625_disprove

theorem c1510_2170_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1510 A op → L2170 A op) := by
  intro claim
  exact (by unfold L2170; decide : ¬ L2170 Bool m10) (claim Bool m10 (by unfold L1510; decide))
#print axioms c1510_2170_disprove

theorem c1510_4504_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1510 A op → L4504 A op) := by
  intro claim
  exact (by unfold L4504; decide : ¬ L4504 Bool m10) (claim Bool m10 (by unfold L1510; decide))
#print axioms c1510_4504_disprove

theorem c19_3309_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L3309 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h y x y))))))
#print axioms c19_3309_prove

theorem c5_3309_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3309 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op x hole))) (Eq.symm (h y y)))) (Eq.symm (h (op x y) x))) (Eq.symm (h y x)))))
#print axioms c5_3309_prove
