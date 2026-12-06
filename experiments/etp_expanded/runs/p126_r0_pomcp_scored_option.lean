import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L78 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z x)))
def L343 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x y))
def L355 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w y))
def L581 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op z z))))
def L805 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w z) u)))
def L1880 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y z)) (op w y))
def L2267 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op y y))) y)
def L2798 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op y z)) w)
def L3595 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op x w) y))
def L3984 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op z w)) y)
def L4356 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y y)) = (op z (op w u))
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

theorem c78_3984_prove : (∀ (A : Type) (op : A → A → A), L78 A op → L3984 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h (op v2 v1) v0 v0)))
  exact (derived1 x y (op y (op z w)))
#print axioms c78_3984_prove

theorem c78_2267_disprove : ¬ (∀ (A : Type) (op : A → A → A), L78 A op → L2267 A op) := by
  intro claim
  exact (by unfold L2267; decide : ¬ L2267 Bool m10) (claim Bool m10 (by unfold L78; decide))
#print axioms c78_2267_disprove

theorem c78_1880_disprove : ¬ (∀ (A : Type) (op : A → A → A), L78 A op → L1880 A op) := by
  intro claim
  exact (by unfold L1880; decide : ¬ L1880 Bool m10) (claim Bool m10 (by unfold L78; decide))
#print axioms c78_1880_disprove

theorem c78_581_disprove : ¬ (∀ (A : Type) (op : A → A → A), L78 A op → L581 A op) := by
  intro claim
  exact (by unfold L581; decide : ¬ L581 Bool m10) (claim Bool m10 (by unfold L78; decide))
#print axioms c78_581_disprove

theorem c78_805_disprove : ¬ (∀ (A : Type) (op : A → A → A), L78 A op → L805 A op) := by
  intro claim
  exact (by unfold L805; decide : ¬ L805 Bool m10) (claim Bool m10 (by unfold L78; decide))
#print axioms c78_805_disprove

theorem c78_2798_disprove : ¬ (∀ (A : Type) (op : A → A → A), L78 A op → L2798 A op) := by
  intro claim
  exact (by unfold L2798; decide : ¬ L2798 Bool m10) (claim Bool m10 (by unfold L78; decide))
#print axioms c78_2798_disprove

theorem c5_3984_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3984 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op y (op z w)))))))
#print axioms c5_3984_prove

theorem c78_4356_disprove : ¬ (∀ (A : Type) (op : A → A → A), L78 A op → L4356 A op) := by
  intro claim
  exact (by unfold L4356; decide : ¬ L4356 Bool m10) (claim Bool m10 (by unfold L78; decide))
#print axioms c78_4356_disprove

theorem c355_3984_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L3984 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  exact (derived1 x y (op y (op z w)))
#print axioms c355_3984_prove

theorem c355_3595_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L3595 A op) := by
  intro A op h w x y z
  exact (h (op x w) x y z)
#print axioms c355_3595_prove

theorem c5_3595_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3595 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op z hole)) (Eq.symm (h y (op x w))))) (Eq.symm (h y z)))))
#print axioms c5_3595_prove
