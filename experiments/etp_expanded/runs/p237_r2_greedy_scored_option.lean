import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L105 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) y))
def L108 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y y) y))
def L430 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x (op y y))))
def L434 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op x (op z z))))
def L905 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op x z) (op w u)))
def L1046 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op y x)) y))
def L1569 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op x x)))
def L2025 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op w y))
def L2188 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) (op z z))
def L2647 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) (op x y)) y)
def L3132 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) z) z)
def L3245 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) w) w)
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

theorem c434_905_disprove : ¬ (∀ (A : Type) (op : A → A → A), L434 A op → L905 A op) := by
  intro claim
  exact (by unfold L905; decide : ¬ L905 Bool m4) (claim Bool m4 (by unfold L434; decide))
#print axioms c434_905_disprove

theorem c434_3245_disprove : ¬ (∀ (A : Type) (op : A → A → A), L434 A op → L3245 A op) := by
  intro claim
  exact (by unfold L3245; decide : ¬ L3245 Bool m4) (claim Bool m4 (by unfold L434; decide))
#print axioms c434_3245_disprove

theorem c434_2025_disprove : ¬ (∀ (A : Type) (op : A → A → A), L434 A op → L2025 A op) := by
  intro claim
  exact (by unfold L2025; decide : ¬ L2025 Bool m4) (claim Bool m4 (by unfold L434; decide))
#print axioms c434_2025_disprove

theorem c434_1569_disprove : ¬ (∀ (A : Type) (op : A → A → A), L434 A op → L1569 A op) := by
  intro claim
  exact (by unfold L1569; decide : ¬ L1569 Bool m4) (claim Bool m4 (by unfold L434; decide))
#print axioms c434_1569_disprove

theorem c434_2188_disprove : ¬ (∀ (A : Type) (op : A → A → A), L434 A op → L2188 A op) := by
  intro claim
  exact (by unfold L2188; decide : ¬ L2188 Bool m4) (claim Bool m4 (by unfold L434; decide))
#print axioms c434_2188_disprove

theorem c434_2647_disprove : ¬ (∀ (A : Type) (op : A → A → A), L434 A op → L2647 A op) := by
  intro claim
  exact (by unfold L2647; decide : ¬ L2647 Bool m4) (claim Bool m4 (by unfold L434; decide))
#print axioms c434_2647_disprove

theorem c434_3132_disprove : ¬ (∀ (A : Type) (op : A → A → A), L434 A op → L3132 A op) := by
  intro claim
  exact (by unfold L3132; decide : ¬ L3132 Bool m4) (claim Bool m4 (by unfold L434; decide))
#print axioms c434_3132_disprove

theorem c434_430_prove : (∀ (A : Type) (op : A → A → A), L434 A op → L430 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c434_430_prove

theorem c434_108_prove : (∀ (A : Type) (op : A → A → A), L434 A op → L108 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 : A, (op v0 (op v1 v1)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h (op v1 v1) v0 v1)))) (Eq.symm (h v0 (op v1 v1) (op v1 v1))))
  have derived3 : ∀ v0 v1 : A, (op (op v0 v0) v1) = (op v0 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (derived2 v1 (op v0 v0)))) (Eq.symm (h (op v0 v0) v1 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (derived3 y y))) (derived2 x y))))
#print axioms c434_108_prove
