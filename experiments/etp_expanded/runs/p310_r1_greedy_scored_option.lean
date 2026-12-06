import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L103 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) z))
def L628 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op x (op (op y z) w)))
def L1214 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w w)) z))
def L1651 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op x z) y))
def L2059 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) x) (op z w))
def L2657 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) (op y z)) z)
def L3043 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z w)) w) u)
def L4004 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op x w)) u)
def L4256 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) z) u)
def L4353 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op z (op w x))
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

theorem c628_4004_disprove : ¬ (∀ (A : Type) (op : A → A → A), L628 A op → L4004 A op) := by
  intro claim
  exact (by unfold L4004; decide : ¬ L4004 Bool m12) (claim Bool m12 (by unfold L628; decide))
#print axioms c628_4004_disprove

theorem c628_4256_disprove : ¬ (∀ (A : Type) (op : A → A → A), L628 A op → L4256 A op) := by
  intro claim
  exact (by unfold L4256; decide : ¬ L4256 Bool m12) (claim Bool m12 (by unfold L628; decide))
#print axioms c628_4256_disprove

theorem c628_4353_disprove : ¬ (∀ (A : Type) (op : A → A → A), L628 A op → L4353 A op) := by
  intro claim
  exact (by unfold L4353; decide : ¬ L4353 Bool m12) (claim Bool m12 (by unfold L628; decide))
#print axioms c628_4353_disprove

theorem c628_1214_disprove : ¬ (∀ (A : Type) (op : A → A → A), L628 A op → L1214 A op) := by
  intro claim
  exact (by unfold L1214; decide : ¬ L1214 Bool m12) (claim Bool m12 (by unfold L628; decide))
#print axioms c628_1214_disprove

theorem c628_3043_disprove : ¬ (∀ (A : Type) (op : A → A → A), L628 A op → L3043 A op) := by
  intro claim
  exact (by unfold L3043; decide : ¬ L3043 Bool m12) (claim Bool m12 (by unfold L628; decide))
#print axioms c628_3043_disprove

theorem c4_2657_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2657 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (Eq.symm (h (op x x) (op y z))))) (Eq.symm (h (op x x) z))) (Eq.symm (h x x)))))
#print axioms c4_2657_prove

theorem c12_2657_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L2657 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (Eq.symm (h (op x x) y z)))) (derived1 (op x x) z)) (derived1 x x))))
#print axioms c12_2657_prove

theorem c12_1651_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L1651 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op x z) y))) (derived1 x y))))
#print axioms c12_1651_prove

theorem c12_2059_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L2059 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x y) x) z w))) (congrArg (fun hole => (op hole x)) (derived1 x y))) (derived1 x x))))
#print axioms c12_2059_prove

theorem c4_2059_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2059 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op (op x y) x) (op z w)))) (congrArg (fun hole => (op hole x)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c4_2059_prove

theorem c4_1651_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1651 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op (op x z) y)))) (Eq.symm (h x y)))))
#print axioms c4_1651_prove
