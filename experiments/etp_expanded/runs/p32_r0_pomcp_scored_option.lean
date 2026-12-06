import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L103 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) z))
def L459 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z (op w y))))
def L565 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y (op z w))))
def L1136 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op z y)) w))
def L1209 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w z)) z))
def L1235 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op x y) z) y))
def L1501 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z (op x w)))
def L1941 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op x x))
def L2662 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op x y)) x)
def L4471 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op x x) z)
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

theorem c459_4_prove : (∀ (A : Type) (op : A → A → A), L459 A op → L4 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v1 v2) v2 v0)))) (Eq.symm (h v0 v0 (op v1 v2) v2)))
  have derived4 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (derived1 v0 v1 (op v0 (op v0 (op v0 v0)))))
  exact (Eq.symm (derived4 x y))
#print axioms c459_4_prove

theorem c459_12_prove : (∀ (A : Type) (op : A → A → A), L459 A op → L12 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v1 v2) v2 v0)))) (Eq.symm (h v0 v0 (op v1 v2) v2)))
  exact (Eq.symm (derived1 x y z))
#print axioms c459_12_prove

theorem c459_103_prove : (∀ (A : Type) (op : A → A → A), L459 A op → L103 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v1 v2) v2 v0)))) (Eq.symm (h v0 v0 (op v1 v2) v2)))
  exact (Eq.symm (derived1 x (op x y) z))
#print axioms c459_103_prove

theorem c4_4471_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L4471 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x (op y y)))) (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x x) z))) (Eq.symm (h x x)))))
#print axioms c4_4471_prove

theorem c459_4471_prove : (∀ (A : Type) (op : A → A → A), L459 A op → L4471 A op) := fun A op h => c4_4471_prove A op (c459_4_prove A op h)
#print axioms c459_4471_prove

theorem c4_2662_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2662 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (Eq.symm (h (op x y) (op x y))))) (congrArg (fun hole => (op hole x)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c4_2662_prove

theorem c459_2662_prove : (∀ (A : Type) (op : A → A → A), L459 A op → L2662 A op) := fun A op h => c4_2662_prove A op (c459_4_prove A op h)
#print axioms c459_2662_prove

theorem c4_1235_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1235 A op) := by
  intro A op h x y z
  exact (h x (op (op (op x y) z) y))
#print axioms c4_1235_prove

theorem c459_1235_prove : (∀ (A : Type) (op : A → A → A), L459 A op → L1235 A op) := fun A op h => c4_1235_prove A op (c459_4_prove A op h)
#print axioms c459_1235_prove

theorem c459_1941_disprove : ¬ (∀ (A : Type) (op : A → A → A), L459 A op → L1941 A op) := by
  intro claim
  exact (by unfold L1941; decide : ¬ L1941 Bool m12) (claim Bool m12 (by unfold L459; decide))
#print axioms c459_1941_disprove

theorem c459_1501_disprove : ¬ (∀ (A : Type) (op : A → A → A), L459 A op → L1501 A op) := by
  intro claim
  exact (by unfold L1501; decide : ¬ L1501 Bool m12) (claim Bool m12 (by unfold L459; decide))
#print axioms c459_1501_disprove

theorem c459_565_disprove : ¬ (∀ (A : Type) (op : A → A → A), L459 A op → L565 A op) := by
  intro claim
  exact (by unfold L565; decide : ¬ L565 Bool m12) (claim Bool m12 (by unfold L459; decide))
#print axioms c459_565_disprove

theorem c12_4471_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L4471 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y y))) (Eq.symm (Eq.trans (Eq.trans rfl (derived1 (op x x) z)) (derived1 x x))))
#print axioms c12_4471_prove

theorem c12_1235_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L1235 A op) := by
  intro A op h x y z
  exact (h x (op (op x y) z) y)
#print axioms c12_1235_prove

theorem c459_1136_disprove : ¬ (∀ (A : Type) (op : A → A → A), L459 A op → L1136 A op) := by
  intro claim
  exact (by unfold L1136; decide : ¬ L1136 Bool m12) (claim Bool m12 (by unfold L459; decide))
#print axioms c459_1136_disprove

theorem c12_2662_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L2662 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (Eq.symm (h (op x y) x y)))) (congrArg (fun hole => (op hole x)) (derived1 x y))) (derived1 x x))))
#print axioms c12_2662_prove

theorem c459_1209_disprove : ¬ (∀ (A : Type) (op : A → A → A), L459 A op → L1209 A op) := by
  intro claim
  exact (by unfold L1209; decide : ¬ L1209 Bool m12) (claim Bool m12 (by unfold L459; decide))
#print axioms c459_1209_disprove
