import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L28 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) x)
def L232 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y y)) y)
def L238 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) x)
def L1097 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op z y)) y))
def L1525 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op y (op x x)))
def L1738 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op z x) x))
def L2975 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) x) z)
def L3372 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op z z)))
def L4458 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z y) z)
def L4508 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x x) z)
def L4576 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op w w) u)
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

theorem c1525_4458_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1525 A op → L4458 A op) := by
  intro claim
  exact (by unfold L4458; decide : ¬ L4458 Bool m10) (claim Bool m10 (by unfold L1525; decide))
#print axioms c1525_4458_disprove

theorem c1525_1097_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1525 A op → L1097 A op) := by
  intro claim
  exact (by unfold L1097; decide : ¬ L1097 Bool m10) (claim Bool m10 (by unfold L1525; decide))
#print axioms c1525_1097_disprove

theorem c1525_4576_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1525 A op → L4576 A op) := by
  intro claim
  exact (by unfold L4576; decide : ¬ L4576 Bool m10) (claim Bool m10 (by unfold L1525; decide))
#print axioms c1525_4576_disprove

theorem c1525_232_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1525 A op → L232 A op) := by
  intro claim
  exact (by unfold L232; decide : ¬ L232 Bool m10) (claim Bool m10 (by unfold L1525; decide))
#print axioms c1525_232_disprove

theorem c1525_2975_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1525 A op → L2975 A op) := by
  intro claim
  exact (by unfold L2975; decide : ¬ L2975 Bool m10) (claim Bool m10 (by unfold L1525; decide))
#print axioms c1525_2975_disprove

theorem c1525_3372_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1525 A op → L3372 A op) := by
  intro claim
  exact (by unfold L3372; decide : ¬ L3372 Bool m10) (claim Bool m10 (by unfold L1525; decide))
#print axioms c1525_3372_disprove

theorem c5_4508_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4508 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h z y)))) (Eq.symm (h z x))) (Eq.symm (Eq.trans rfl (Eq.symm (h z (op x x))))))
#print axioms c5_4508_prove

theorem c5_1738_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1738 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op y y) hole)) (Eq.symm (h x (op z x))))) (Eq.symm (h x (op y y))))))
#print axioms c5_1738_prove
