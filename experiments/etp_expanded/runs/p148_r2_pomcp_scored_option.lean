import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L3 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x x)
def L267 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) y)
def L377 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) x)
def L631 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op x x) z)))
def L2617 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z z) w)) u)
def L3082 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) y) z) y)
def L3236 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) y) u)
def L3264 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op y (op z x)))
def L3862 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op (op x (op x x)) x)
def L3889 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op y x)) z)
def L4295 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op y (op z x))
def L4472 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op (op x y) x)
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

theorem c631_3_prove : (∀ (A : Type) (op : A → A → A), L631 A op → L3 A op) := by
  intro A op h x
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v0 v0) v0)))) (Eq.symm (h v0 v1 (op (op v1 v1) v0))))
  exact (Eq.symm (derived1 x x))
#print axioms c631_3_prove

theorem c631_377_prove : (∀ (A : Type) (op : A → A → A), L631 A op → L377 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v0 v0) v0)))) (Eq.symm (h v0 v1 (op (op v1 v1) v0))))
  exact (Eq.symm (derived1 (op x y) x))
#print axioms c631_377_prove

theorem c3_3862_prove : (∀ (A : Type) (op : A → A → A), L3 A op → L3862 A op) := by
  intro A op h x
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x))) (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op x hole) x)) (Eq.symm (h x)))) (congrArg (fun hole => (op hole x)) (Eq.symm (h x)))) (Eq.symm (h x)))))
#print axioms c3_3862_prove

theorem c631_3862_prove : (∀ (A : Type) (op : A → A → A), L631 A op → L3862 A op) := fun A op h => c3_3862_prove A op (c631_3_prove A op h)
#print axioms c631_3862_prove

theorem c631_267_prove : (∀ (A : Type) (op : A → A → A), L631 A op → L267 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v0 v0) v0)))) (Eq.symm (h v0 v1 (op (op v1 v1) v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (derived1 (op x y) z))) (derived1 (op x y) y)) (derived1 x y))))
#print axioms c631_267_prove

theorem c267_3264_prove : (∀ (A : Type) (op : A → A → A), L267 A op → L3264 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 v1)))) (Eq.symm (h (op v0 v2) v1 v2)))
  exact (derived1 x x (op y (op z x)))
#print axioms c267_3264_prove

theorem c631_3264_prove : (∀ (A : Type) (op : A → A → A), L631 A op → L3264 A op) := fun A op h => c267_3264_prove A op (c631_267_prove A op h)
#print axioms c631_3264_prove

theorem c631_2617_disprove : ¬ (∀ (A : Type) (op : A → A → A), L631 A op → L2617 A op) := by
  intro claim
  exact (by unfold L2617; decide : ¬ L2617 Bool m12) (claim Bool m12 (by unfold L631; decide))
#print axioms c631_2617_disprove

theorem c631_3889_disprove : ¬ (∀ (A : Type) (op : A → A → A), L631 A op → L3889 A op) := by
  intro claim
  exact (by unfold L3889; decide : ¬ L3889 Bool m12) (claim Bool m12 (by unfold L631; decide))
#print axioms c631_3889_disprove

theorem c631_3236_disprove : ¬ (∀ (A : Type) (op : A → A → A), L631 A op → L3236 A op) := by
  intro claim
  exact (by unfold L3236; decide : ¬ L3236 Bool m12) (claim Bool m12 (by unfold L631; decide))
#print axioms c631_3236_disprove

theorem c631_3082_prove : (∀ (A : Type) (op : A → A → A), L631 A op → L3082 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v0 v0) v0)))) (Eq.symm (h v0 v1 (op (op v1 v1) v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (derived1 (op (op x y) y) z))) (derived1 (op (op x y) y) y)) (derived1 (op x y) y)) (derived1 x y))))
#print axioms c631_3082_prove

theorem c631_4472_prove : (∀ (A : Type) (op : A → A → A), L631 A op → L4472 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v0 v0) v0)))) (Eq.symm (h v0 v1 (op (op v1 v1) v0))))
  exact (Eq.trans (Eq.trans rfl (derived1 x (op y y))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (derived1 x y))) (derived1 x x))))
#print axioms c631_4472_prove

theorem c631_4295_disprove : ¬ (∀ (A : Type) (op : A → A → A), L631 A op → L4295 A op) := by
  intro claim
  exact (by unfold L4295; decide : ¬ L4295 Bool m12) (claim Bool m12 (by unfold L631; decide))
#print axioms c631_4295_disprove
