import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L31 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) x)
def L68 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z x)))
def L551 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op x (op w z))))
def L869 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x x) (op x x)))
def L875 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x x) (op z x)))
def L898 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op z y)))
def L2264 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op y x))) y)
def L2337 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y (op y x))) x)
def L2492 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op x (op (op y z) w)) u)
def L2707 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) (op y x)) y)
def L4119 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x x) x) z)
def L4590 (A : Type) (op : A → A → A) := ∀ x y : A, (op (op x x) x) = (op (op y y) x)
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

theorem c2337_4119_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2337 A op → L4119 A op) := by
  intro claim
  exact (by unfold L4119; decide : ¬ L4119 Bool m10) (claim Bool m10 (by unfold L2337; decide))
#print axioms c2337_4119_disprove

theorem c2337_2264_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2337 A op → L2264 A op) := by
  intro claim
  exact (by unfold L2264; decide : ¬ L2264 Bool m10) (claim Bool m10 (by unfold L2337; decide))
#print axioms c2337_2264_disprove

theorem c2337_2492_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2337 A op → L2492 A op) := by
  intro claim
  exact (by unfold L2492; decide : ¬ L2492 Bool m10) (claim Bool m10 (by unfold L2337; decide))
#print axioms c2337_2492_disprove

theorem c2337_551_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2337 A op → L551 A op) := by
  intro claim
  exact (by unfold L551; decide : ¬ L551 Bool m10) (claim Bool m10 (by unfold L2337; decide))
#print axioms c2337_551_disprove

theorem c2337_898_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2337 A op → L898 A op) := by
  intro claim
  exact (by unfold L898; decide : ¬ L898 Bool m10) (claim Bool m10 (by unfold L2337; decide))
#print axioms c2337_898_disprove

theorem c2337_2707_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2337 A op → L2707 A op) := by
  intro claim
  exact (by unfold L2707; decide : ¬ L2707 Bool m10) (claim Bool m10 (by unfold L2337; decide))
#print axioms c2337_2707_disprove

theorem c68_4590_prove : (∀ (A : Type) (op : A → A → A), L68 A op → L4590 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v2 v1) v2)))) (Eq.symm (h (op v2 v1) v0 v1)))
  exact (derived1 (op x x) x (op y y))
#print axioms c68_4590_prove

theorem c869_4590_prove : (∀ (A : Type) (op : A → A → A), L869 A op → L4590 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op (op v1 v1) (op v1 v1)))))) (Eq.symm (h (op v1 v1) v0)))
  exact (Eq.trans (Eq.trans rfl (derived1 (op x x) x)) (Eq.symm (Eq.trans rfl (derived1 (op y y) x))))
#print axioms c869_4590_prove

theorem c68_875_prove : (∀ (A : Type) (op : A → A → A), L68 A op → L875 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v2 v1) v2)))) (Eq.symm (h (op v2 v1) v0 v1)))
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 v3 (op v2 v3) v1))) (Eq.symm (h v3 v0 v2)))
  exact (Eq.symm (derived3 y (op x x) z x))
#print axioms c68_875_prove

theorem c869_875_prove : (∀ (A : Type) (op : A → A → A), L869 A op → L875 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op (op v1 v1) (op v1 v1)))))) (Eq.symm (h (op v1 v1) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op (op x x) hole))) (derived1 z x))) (Eq.symm (h x y)))))
#print axioms c869_875_prove

theorem c31_4590_prove : (∀ (A : Type) (op : A → A → A), L31 A op → L4590 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x))) (Eq.symm (Eq.trans rfl (Eq.symm (h x y)))))
#print axioms c31_4590_prove
