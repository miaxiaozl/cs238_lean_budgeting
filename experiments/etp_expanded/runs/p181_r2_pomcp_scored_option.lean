import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L345 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x w))
def L993 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z z) (op w u)))
def L1622 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op w u)))
def L1748 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op z z) z))
def L1971 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z x)) (op w y))
def L2376 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op x w))) x)
def L3395 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op x (op w u)))
def L3555 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op y x) x))
def L3834 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z z) (op w w))
def L3995 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op x y)) w)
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

theorem c3995_44_prove : (∀ (A : Type) (op : A → A → A), L3995 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op v3 v4) v0 v1 v0)))) (Eq.symm (h v2 v3 v4 (op v0 (op v0 v1)))))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived1 v0 (op v0 v1) v0 v2 v3))
  exact (derived5 x y y z)
#print axioms c3995_44_prove

theorem c44_3834_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3834 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z z) (op w w))
#print axioms c44_3834_prove

theorem c3995_3834_prove : (∀ (A : Type) (op : A → A → A), L3995 A op → L3834 A op) := fun A op h => c44_3834_prove A op (c3995_44_prove A op h)
#print axioms c3995_3834_prove

theorem c44_3395_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3395 A op) := by
  intro A op h u w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op x (op w u)))
#print axioms c44_3395_prove

theorem c3995_3395_prove : (∀ (A : Type) (op : A → A → A), L3995 A op → L3395 A op) := fun A op h => c44_3395_prove A op (c3995_44_prove A op h)
#print axioms c3995_3395_prove

theorem c44_3555_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3555 A op) := by
  intro A op h x y
  exact (h x y (op (op y x) x))
#print axioms c44_3555_prove

theorem c3995_3555_prove : (∀ (A : Type) (op : A → A → A), L3995 A op → L3555 A op) := fun A op h => c44_3555_prove A op (c3995_44_prove A op h)
#print axioms c3995_3555_prove

theorem c3995_345_prove : (∀ (A : Type) (op : A → A → A), L3995 A op → L345 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op v3 v4) v0 v1 v0)))) (Eq.symm (h v2 v3 v4 (op v0 (op v0 v1)))))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived1 v0 (op v0 v1) v0 v2 v3))
  exact (derived5 x y z (op x w))
#print axioms c3995_345_prove

theorem c3995_41_prove : (∀ (A : Type) (op : A → A → A), L3995 A op → L41 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op v3 v4) v0 v1 v0)))) (Eq.symm (h v2 v3 v4 (op v0 (op v0 v1)))))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived1 v0 (op v0 v1) v0 v2 v3))
  exact (derived5 x x y z)
#print axioms c3995_41_prove

theorem c3995_2376_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3995 A op → L2376 A op) := by
  intro claim
  exact (by unfold L2376; decide : ¬ L2376 Bool m0) (claim Bool m0 (by unfold L3995; decide))
#print axioms c3995_2376_disprove

theorem c3995_1971_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3995 A op → L1971 A op) := by
  intro claim
  exact (by unfold L1971; decide : ¬ L1971 Bool m0) (claim Bool m0 (by unfold L3995; decide))
#print axioms c3995_1971_disprove

theorem c41_3555_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3555 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y y (op (op y x) x))
#print axioms c41_3555_prove

theorem c41_3395_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3395 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op x (op w u)))
#print axioms c41_3395_prove

theorem c41_3834_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3834 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op z z) (op w w))
#print axioms c41_3834_prove

theorem c3995_1622_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3995 A op → L1622 A op) := by
  intro claim
  exact (by unfold L1622; decide : ¬ L1622 Bool m0) (claim Bool m0 (by unfold L3995; decide))
#print axioms c3995_1622_disprove

theorem c345_3555_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L3555 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (derived2 x y y (op y x) x)
#print axioms c345_3555_prove

theorem c345_3834_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L3834 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op v2 (op v3 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v3))) (h v4 v3 (op v0 v0) v2))
  exact (derived2 x y (op z z) w w)
#print axioms c345_3834_prove

theorem c3995_993_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3995 A op → L993 A op) := by
  intro claim
  exact (by unfold L993; decide : ¬ L993 Bool m0) (claim Bool m0 (by unfold L3995; decide))
#print axioms c3995_993_disprove

theorem c345_3395_prove : (∀ (A : Type) (op : A → A → A), L345 A op → L3395 A op) := by
  intro A op h u w x y z
  exact (h (op w u) x y z)
#print axioms c345_3395_prove

theorem c3995_1748_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3995 A op → L1748 A op) := by
  intro claim
  exact (by unfold L1748; decide : ¬ L1748 Bool m0) (claim Bool m0 (by unfold L3995; decide))
#print axioms c3995_1748_disprove
