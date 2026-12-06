import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L212 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) y)
def L216 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) z)
def L930 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) (op y x)))
def L2225 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op z w))
def L2257 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op x y))) y)
def L2278 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op z y))) y)
def L3069 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x y) x) y) y)
def L3391 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x (op w x)))
def L3581 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op y (op (op z w) u))
def L3860 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) (op u u))
def L4408 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op (op y y) x)
def L4605 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) y) = (op (op y x) x)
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

theorem c2278_930_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2278 A op → L930 A op) := by
  intro claim
  exact (by unfold L930; decide : ¬ L930 Bool m3) (claim Bool m3 (by unfold L2278; decide))
#print axioms c2278_930_disprove

theorem c2278_3391_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2278 A op → L3391 A op) := by
  intro claim
  exact (by unfold L3391; decide : ¬ L3391 Bool m3) (claim Bool m3 (by unfold L2278; decide))
#print axioms c2278_3391_disprove

theorem c2278_4408_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2278 A op → L4408 A op) := by
  intro claim
  exact (by unfold L4408; decide : ¬ L4408 Bool m3) (claim Bool m3 (by unfold L2278; decide))
#print axioms c2278_4408_disprove

theorem c2278_4605_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2278 A op → L4605 A op) := by
  intro claim
  exact (by unfold L4605; decide : ¬ L4605 Bool m3) (claim Bool m3 (by unfold L2278; decide))
#print axioms c2278_4605_disprove

theorem c2278_2225_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2278 A op → L2225 A op) := by
  intro claim
  exact (by unfold L2225; decide : ¬ L2225 Bool m3) (claim Bool m3 (by unfold L2278; decide))
#print axioms c2278_2225_disprove

theorem c2278_3860_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2278 A op → L3860 A op) := by
  intro claim
  exact (by unfold L3860; decide : ¬ L3860 Bool m3) (claim Bool m3 (by unfold L2278; decide))
#print axioms c2278_3860_disprove

theorem c2278_3581_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2278 A op → L3581 A op) := by
  intro claim
  exact (by unfold L3581; decide : ¬ L3581 Bool m3) (claim Bool m3 (by unfold L2278; decide))
#print axioms c2278_3581_disprove

theorem c2278_2257_prove : (∀ (A : Type) (op : A → A → A), L2278 A op → L2257 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c2278_2257_prove

theorem c216_3069_prove : (∀ (A : Type) (op : A → A → A), L216 A op → L3069 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h v0 (op v1 (op v0 v2)) v2)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived1 (op (op x y) x) y y)) (derived1 x y x))))
#print axioms c216_3069_prove

theorem c2278_212_prove : (∀ (A : Type) (op : A → A → A), L2278 A op → L212 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v2)) v1) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 hole)) v1)) (Eq.symm (h v2 v1 v0)))) (Eq.symm (h v0 v1 (op v2 (op v1 (op v0 v1))))))
  exact (Eq.symm (derived1 x y y))
#print axioms c2278_212_prove
