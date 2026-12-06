import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L349 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y w))
def L601 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op z w))))
def L1464 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op z (op x w)))
def L1611 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op y w)))
def L1777 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y y) y))
def L2219 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op y z))
def L2375 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op x z))) w)
def L3614 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op y w) w))
def L3845 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) (op y u))
def L4094 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op y y) y) y)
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

theorem c3614_4094_prove : (∀ (A : Type) (op : A → A → A), L3614 A op → L4094 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v4 (op (op v2 v0) v0)))))) (Eq.symm (h (op (op v2 v0) v0) v3 v4 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived2 v0 (op v1 v0) v0 v2 v3))
  exact (derived8 x x (op (op y y) y) y)
#print axioms c3614_4094_prove

theorem c3614_3845_prove : (∀ (A : Type) (op : A → A → A), L3614 A op → L3845 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v4 (op (op v2 v0) v0)))))) (Eq.symm (h (op (op v2 v0) v0) v3 v4 v0)))
  exact (Eq.symm (derived2 (op z w) y u x y))
#print axioms c3614_3845_prove

theorem c3614_349_prove : (∀ (A : Type) (op : A → A → A), L3614 A op → L349 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v4 (op (op v2 v0) v0)))))) (Eq.symm (h (op (op v2 v0) v0) v3 v4 v0)))
  exact (Eq.symm (derived2 z y w x y))
#print axioms c3614_349_prove

theorem c3614_44_prove : (∀ (A : Type) (op : A → A → A), L3614 A op → L44 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v4 (op (op v2 v0) v0)))))) (Eq.symm (h (op (op v2 v0) v0) v3 v4 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived2 v0 (op v1 v0) v0 v2 v3))
  exact (derived8 x y y z)
#print axioms c3614_44_prove

theorem c3614_1464_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3614 A op → L1464 A op) := by
  intro claim
  exact (by unfold L1464; decide : ¬ L1464 Bool m0) (claim Bool m0 (by unfold L3614; decide))
#print axioms c3614_1464_disprove

theorem c3614_46_prove : (∀ (A : Type) (op : A → A → A), L3614 A op → L46 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v4 (op (op v2 v0) v0)))))) (Eq.symm (h (op (op v2 v0) v0) v3 v4 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived2 v0 (op v1 v0) v0 v2 v3))
  exact (derived8 x y z w)
#print axioms c3614_46_prove

theorem c349_3845_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L3845 A op) := by
  intro A op h u w x y z
  exact (h u x y (op z w))
#print axioms c349_3845_prove

theorem c3614_1611_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3614 A op → L1611 A op) := by
  intro claim
  exact (by unfold L1611; decide : ¬ L1611 Bool m0) (claim Bool m0 (by unfold L3614; decide))
#print axioms c3614_1611_disprove

theorem c46_3845_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3845 A op) := by
  intro A op h u w x y z
  exact (h (op y u) x y (op z w))
#print axioms c46_3845_prove

theorem c46_4094_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4094 A op) := by
  intro A op h x y
  exact (h y x x (op (op y y) y))
#print axioms c46_4094_prove

theorem c349_4094_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L4094 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v4)))) (Eq.symm (h (op v2 v0) v3 v4 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived2 v0 v1 v0 v2 v3))
  exact (derived6 x x (op (op y y) y) y)
#print axioms c349_4094_prove

theorem c3614_2375_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3614 A op → L2375 A op) := by
  intro claim
  exact (by unfold L2375; decide : ¬ L2375 Bool m0) (claim Bool m0 (by unfold L3614; decide))
#print axioms c3614_2375_disprove

theorem c44_3845_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3845 A op) := by
  intro A op h u w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z w) (op y u))
#print axioms c44_3845_prove

theorem c3614_601_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3614 A op → L601 A op) := by
  intro claim
  exact (by unfold L601; decide : ¬ L601 Bool m0) (claim Bool m0 (by unfold L3614; decide))
#print axioms c3614_601_disprove

theorem c44_4094_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4094 A op) := by
  intro A op h x y
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x x (op (op y y) y) y)
#print axioms c44_4094_prove

theorem c3614_1777_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3614 A op → L1777 A op) := by
  intro claim
  exact (by unfold L1777; decide : ¬ L1777 Bool m0) (claim Bool m0 (by unfold L3614; decide))
#print axioms c3614_1777_disprove

theorem c3614_2219_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3614 A op → L2219 A op) := by
  intro claim
  exact (by unfold L2219; decide : ¬ L2219 Bool m0) (claim Bool m0 (by unfold L3614; decide))
#print axioms c3614_2219_disprove
