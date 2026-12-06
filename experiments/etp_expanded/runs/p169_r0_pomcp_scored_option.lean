import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L353 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z w))
def L427 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x (op x y))))
def L1180 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op z x)) x))
def L2033 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op u u))
def L3634 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w x) y))
def L3651 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w w) w))
def L3801 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z x) (op w u))
def L3849 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op z w))
def L4121 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op x x) y) y)
def L4521 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op x w) w)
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

theorem c353_4521_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L4521 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x (op y z) (op x w) w)
#print axioms c353_4521_prove

theorem c3651_44_prove : (∀ (A : Type) (op : A → A → A), L3651 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y y z)
#print axioms c3651_44_prove

theorem c44_3849_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3849 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z w) (op z w))
#print axioms c44_3849_prove

theorem c3651_3849_prove : (∀ (A : Type) (op : A → A → A), L3651 A op → L3849 A op) := fun A op h => c44_3849_prove A op (c3651_44_prove A op h)
#print axioms c3651_3849_prove

theorem c44_4121_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4121 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived2 x y (op (op x x) y))
#print axioms c44_4121_prove

theorem c3651_4121_prove : (∀ (A : Type) (op : A → A → A), L3651 A op → L4121 A op) := fun A op h => c44_4121_prove A op (c3651_44_prove A op h)
#print axioms c3651_4121_prove

theorem c44_3801_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3801 A op) := by
  intro A op h u w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z x) (op w u))
#print axioms c44_3801_prove

theorem c3651_3801_prove : (∀ (A : Type) (op : A → A → A), L3651 A op → L3801 A op) := fun A op h => c44_3801_prove A op (c3651_44_prove A op h)
#print axioms c3651_3801_prove

theorem c44_3634_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3634 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op (op w x) y))
#print axioms c44_3634_prove

theorem c3651_3634_prove : (∀ (A : Type) (op : A → A → A), L3651 A op → L3634 A op) := fun A op h => c44_3634_prove A op (c3651_44_prove A op h)
#print axioms c3651_3634_prove

theorem c44_4521_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4521 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y z) (op x w) w)
#print axioms c44_4521_prove

theorem c3651_4521_prove : (∀ (A : Type) (op : A → A → A), L3651 A op → L4521 A op) := fun A op h => c44_4521_prove A op (c3651_44_prove A op h)
#print axioms c3651_4521_prove

theorem c3651_2033_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3651 A op → L2033 A op) := by
  intro claim
  exact (by unfold L2033; decide : ¬ L2033 Bool m0) (claim Bool m0 (by unfold L3651; decide))
#print axioms c3651_2033_disprove

theorem c3651_353_prove : (∀ (A : Type) (op : A → A → A), L3651 A op → L353 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z (op z w))
#print axioms c3651_353_prove

theorem c3651_46_prove : (∀ (A : Type) (op : A → A → A), L3651 A op → L46 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z w)
#print axioms c3651_46_prove

theorem c46_3801_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3801 A op) := by
  intro A op h u w x y z
  exact (h (op w u) x y (op z x))
#print axioms c46_3801_prove

theorem c3651_427_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3651 A op → L427 A op) := by
  intro claim
  exact (by unfold L427; decide : ¬ L427 Bool m0) (claim Bool m0 (by unfold L3651; decide))
#print axioms c3651_427_disprove

theorem c3651_1180_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3651 A op → L1180 A op) := by
  intro claim
  exact (by unfold L1180; decide : ¬ L1180 Bool m0) (claim Bool m0 (by unfold L3651; decide))
#print axioms c3651_1180_disprove
