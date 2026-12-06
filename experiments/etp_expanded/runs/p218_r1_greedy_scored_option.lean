import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L372 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) z)
def L394 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) x)
def L1027 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x (op y x)) z))
def L1834 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x x)) (op y x))
def L3030 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) y) y)
def L3089 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) z) y) x)
def L3209 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) y) w) u)
def L3283 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op y (op y z)))
def L3496 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op z y) y))
def L3785 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op x x))
def L4460 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z z) x)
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

theorem c3283_3089_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3283 A op → L3089 A op) := by
  intro claim
  exact (by unfold L3089; decide : ¬ L3089 Bool m0) (claim Bool m0 (by unfold L3283; decide))
#print axioms c3283_3089_disprove

theorem c3283_3030_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3283 A op → L3030 A op) := by
  intro claim
  exact (by unfold L3030; decide : ¬ L3030 Bool m0) (claim Bool m0 (by unfold L3283; decide))
#print axioms c3283_3030_disprove

theorem c3283_1027_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3283 A op → L1027 A op) := by
  intro claim
  exact (by unfold L1027; decide : ¬ L1027 Bool m0) (claim Bool m0 (by unfold L3283; decide))
#print axioms c3283_1027_disprove

theorem c3283_1834_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3283 A op → L1834 A op) := by
  intro claim
  exact (by unfold L1834; decide : ¬ L1834 Bool m0) (claim Bool m0 (by unfold L3283; decide))
#print axioms c3283_1834_disprove

theorem c3283_3209_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3283 A op → L3209 A op) := by
  intro claim
  exact (by unfold L3209; decide : ¬ L3209 Bool m0) (claim Bool m0 (by unfold L3283; decide))
#print axioms c3283_3209_disprove

theorem c44_4460_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4460 A op) := by
  intro A op h x y z
  exact (Eq.symm (h (op z z) x (op y x)))
#print axioms c44_4460_prove

theorem c394_3785_prove : (∀ (A : Type) (op : A → A → A), L394 A op → L3785 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op (op v2 v0) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op v2 v0) v0 v3))
  exact (derived6 x y z (op x x))
#print axioms c394_3785_prove

theorem c44_3785_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3785 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z x) (op x x))
#print axioms c44_3785_prove

theorem c394_3496_prove : (∀ (A : Type) (op : A → A → A), L394 A op → L3496 A op) := by
  intro A op h x y z
  have step0 : (op x x) = (op (op x x) x) := h x x x
  have step1 : (op x y) = (op (op x x) x) := h x y x
  have step2 : (op (op x y) x) = (op (op x x) x) := congr (congrArg op (Eq.trans step1 (Eq.symm step0))) rfl
  have step3 : (op (op x y) x) = (op (op x (op x y)) (op x y)) := h (op x y) x x
  have step4 : (op (op x y) y) = (op (op x (op x y)) (op x y)) := h (op x y) y x
  have step5 : (op y (op (op z y) y)) = (op (op x y) y) := h y (op (op z y) y) x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step2)) step3) (Eq.symm step4)) (Eq.symm step5))
#print axioms c394_3496_prove

theorem c44_3496_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3496 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x x y (op (op z y) y))
#print axioms c44_3496_prove

theorem c394_4460_prove : (∀ (A : Type) (op : A → A → A), L394 A op → L4460 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (derived1 v0 v2 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived7 z z x (op y x)))
#print axioms c394_4460_prove
