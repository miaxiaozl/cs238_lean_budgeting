import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L9 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x y))
def L61 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z w)))
def L997 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op x w)))
def L1037 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op x x)) z))
def L1250 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y y) x) z))
def L1498 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op x x)))
def L2285 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y (op z w))) x)
def L2787 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y x)) x)
def L3307 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x (op x z)))
def L3975 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z y)) x)
def L4347 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op y (op z w))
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

theorem c1037_3975_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1037 A op → L3975 A op) := by
  intro claim
  exact (by unfold L3975; decide : ¬ L3975 Bool m12) (claim Bool m12 (by unfold L1037; decide))
#print axioms c1037_3975_disprove

theorem c1037_1498_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1037 A op → L1498 A op) := by
  intro claim
  exact (by unfold L1498; decide : ¬ L1498 Bool m12) (claim Bool m12 (by unfold L1037; decide))
#print axioms c1037_1498_disprove

theorem c1037_4347_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1037 A op → L4347 A op) := by
  intro claim
  exact (by unfold L4347; decide : ¬ L4347 Bool m12) (claim Bool m12 (by unfold L1037; decide))
#print axioms c1037_4347_disprove

theorem c1037_2787_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1037 A op → L2787 A op) := by
  intro claim
  exact (by unfold L2787; decide : ¬ L2787 Bool m12) (claim Bool m12 (by unfold L1037; decide))
#print axioms c1037_2787_disprove

theorem c61_2285_prove : (∀ (A : Type) (op : A → A → A), L61 A op → L2285 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h (op v0 v0) v0 v1 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (Eq.symm (h w x y z)))) (derived1 x x))))
#print axioms c61_2285_prove

theorem c1037_997_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1037 A op → L997 A op) := by
  intro claim
  exact (by unfold L997; decide : ¬ L997 Bool m12) (claim Bool m12 (by unfold L1037; decide))
#print axioms c1037_997_disprove

theorem c4_1250_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1250 A op) := by
  intro A op h x y z
  exact (h x (op (op (op y y) x) z))
#print axioms c4_1250_prove

theorem c61_1250_prove : (∀ (A : Type) (op : A → A → A), L61 A op → L1250 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h (op v0 v0) v0 v1 v0)))
  exact (Eq.symm (derived1 x (op (op (op y y) x) z)))
#print axioms c61_1250_prove

theorem c4_3307_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3307 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op x (op x z)))))))
#print axioms c4_3307_prove

theorem c4_2285_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2285 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (Eq.symm (h x (op y (op z w)))))) (Eq.symm (h x x)))))
#print axioms c4_2285_prove

theorem c61_3307_prove : (∀ (A : Type) (op : A → A → A), L61 A op → L3307 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h (op v0 v0) v0 v1 v0)))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans rfl (Eq.symm (h z x x x)))))
#print axioms c61_3307_prove
