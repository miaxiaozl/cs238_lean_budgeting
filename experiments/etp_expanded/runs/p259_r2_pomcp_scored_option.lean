import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L28 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) x)
def L280 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) x) x)
def L286 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) x)
def L924 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y y) (op z z)))
def L2233 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op u y))
def L2236 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op u u))
def L2610 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) z)) y)
def L2645 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) (op x x)) y)
def L2749 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op y z)) x)
def L2947 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op y y)) x) y)
def L3159 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) z) x) x)
def L3505 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op z w) z))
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

theorem c2749_3159_prove : (∀ (A : Type) (op : A → A → A), L2749 A op → L3159 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op (op v0 v0) v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op (op v0 v0) v1) v0 v0)))) (Eq.symm (h v2 (op v0 v0) v1)))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (derived1 (op v0 v0) v0 v1))
  exact (Eq.symm (derived2 (op (op (op y y) z) x) x))
#print axioms c2749_3159_prove

theorem c2749_28_prove : (∀ (A : Type) (op : A → A → A), L2749 A op → L28 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op (op v0 v0) v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op (op v0 v0) v1) v0 v0)))) (Eq.symm (h v2 (op v0 v0) v1)))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (derived1 (op v0 v0) v0 v1))
  exact (Eq.symm (derived2 (op y x) x))
#print axioms c2749_28_prove

theorem c2749_280_prove : (∀ (A : Type) (op : A → A → A), L2749 A op → L280 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op (op v0 v0) v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op (op v0 v0) v1) v0 v0)))) (Eq.symm (h v2 (op v0 v0) v1)))
  exact (Eq.symm (derived1 y x x))
#print axioms c2749_280_prove

theorem c286_3159_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L3159 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op (op (op y y) z) x) x))
#print axioms c286_3159_prove

theorem c2749_2645_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2749 A op → L2645 A op) := by
  intro claim
  exact (by unfold L2645; decide : ¬ L2645 Bool m10) (claim Bool m10 (by unfold L2749; decide))
#print axioms c2749_2645_disprove

theorem c2749_286_prove : (∀ (A : Type) (op : A → A → A), L2749 A op → L286 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op (op v0 v0) v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h (op (op v0 v0) v1) v0 v0)))) (Eq.symm (h v2 (op v0 v0) v1)))
  exact (Eq.symm (derived1 y z x))
#print axioms c2749_286_prove

theorem c28_3159_prove : (∀ (A : Type) (op : A → A → A), L28 A op → L3159 A op) := by
  intro A op h x y z
  exact (h x (op (op y y) z))
#print axioms c28_3159_prove

theorem c2749_2236_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2749 A op → L2236 A op) := by
  intro claim
  exact (by unfold L2236; decide : ¬ L2236 Bool m10) (claim Bool m10 (by unfold L2749; decide))
#print axioms c2749_2236_disprove

theorem c2749_2233_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2749 A op → L2233 A op) := by
  intro claim
  exact (by unfold L2233; decide : ¬ L2233 Bool m10) (claim Bool m10 (by unfold L2749; decide))
#print axioms c2749_2233_disprove

theorem c2749_2947_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2749 A op → L2947 A op) := by
  intro claim
  exact (by unfold L2947; decide : ¬ L2947 Bool m10) (claim Bool m10 (by unfold L2749; decide))
#print axioms c2749_2947_disprove

theorem c2749_2610_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2749 A op → L2610 A op) := by
  intro claim
  exact (by unfold L2610; decide : ¬ L2610 Bool m10) (claim Bool m10 (by unfold L2749; decide))
#print axioms c2749_2610_disprove

theorem c2749_3505_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2749 A op → L3505 A op) := by
  intro claim
  exact (by unfold L3505; decide : ¬ L3505 Bool m10) (claim Bool m10 (by unfold L2749; decide))
#print axioms c2749_3505_disprove

theorem c2749_924_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2749 A op → L924 A op) := by
  intro claim
  exact (by unfold L924; decide : ¬ L924 Bool m10) (claim Bool m10 (by unfold L2749; decide))
#print axioms c2749_924_disprove
