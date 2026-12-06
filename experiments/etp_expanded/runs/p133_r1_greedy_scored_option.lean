import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L345 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x w))
def L349 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y w))
def L1626 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op u w)))
def L1901 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x y)) (op z y))
def L2387 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op y y))) z)
def L2396 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op y w))) w)
def L2903 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op x x)) y) y)
def L3009 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) x) z)
def L3386 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x (op y w)))
def L3399 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y (op x w)))
def L4103 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op y z) x) w)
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

theorem c3399_1901_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3399 A op → L1901 A op) := by
  intro claim
  exact (by unfold L1901; decide : ¬ L1901 Bool m0) (claim Bool m0 (by unfold L3399; decide))
#print axioms c3399_1901_disprove

theorem c3399_2903_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3399 A op → L2903 A op) := by
  intro claim
  exact (by unfold L2903; decide : ¬ L2903 Bool m0) (claim Bool m0 (by unfold L3399; decide))
#print axioms c3399_2903_disprove

theorem c3399_1626_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3399 A op → L1626 A op) := by
  intro claim
  exact (by unfold L1626; decide : ¬ L1626 Bool m0) (claim Bool m0 (by unfold L3399; decide))
#print axioms c3399_1626_disprove

theorem c3399_2396_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3399 A op → L2396 A op) := by
  intro claim
  exact (by unfold L2396; decide : ¬ L2396 Bool m0) (claim Bool m0 (by unfold L3399; decide))
#print axioms c3399_2396_disprove

theorem c3399_2387_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3399 A op → L2387 A op) := by
  intro claim
  exact (by unfold L2387; decide : ¬ L2387 Bool m0) (claim Bool m0 (by unfold L3399; decide))
#print axioms c3399_2387_disprove

theorem c3399_3009_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3399 A op → L3009 A op) := by
  intro claim
  exact (by unfold L3009; decide : ¬ L3009 Bool m0) (claim Bool m0 (by unfold L3399; decide))
#print axioms c3399_3009_disprove

theorem c3399_3386_prove : (∀ (A : Type) (op : A → A → A), L3399 A op → L3386 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v3)))) (Eq.symm (h (op v1 v0) v2 v3 v0)))
  have derived9 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v4))) (Eq.symm (derived1 v2 v3 v4 (op v1 (op v0 v0)))))
  exact (derived9 x y z x (op y w))
#print axioms c3399_3386_prove

theorem c345_4103_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L4103 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v2))) (derived1 v2 (op v0 v0) v3))
  exact (derived5 x x (op (op y z) x) w)
#print axioms c345_4103_prove

theorem c3399_345_prove : (∀ (A : Type) (op : A → A → A), L3399 A op → L345 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v3)))) (Eq.symm (h (op v1 v0) v2 v3 v0)))
  have derived9 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v4))) (Eq.symm (derived1 v2 v3 v4 (op v1 (op v0 v0)))))
  exact (derived9 x y z x w)
#print axioms c3399_345_prove

theorem c3399_4103_prove : (∀ (A : Type) (op : A → A → A), L3399 A op → L4103 A op) := fun A op h => c345_4103_prove A op (c3399_345_prove A op h)
#print axioms c3399_4103_prove
