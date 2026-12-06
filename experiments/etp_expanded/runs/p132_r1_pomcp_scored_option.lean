import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L334 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x z))
def L338 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z x))
def L1082 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x (op y x)) x))
def L1942 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op x y))
def L2276 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y (op z x))) w)
def L2640 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) u)) z)
def L3556 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op y x) y))
def L3632 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op z w) u))
def L3960 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op x z)) w)
def L4360 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op x (op w z))
def L4542 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op z x) z)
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

theorem c3632_44_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y z)
#print axioms c3632_44_prove

theorem c44_3960_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3960 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op y (op x z)) w)
#print axioms c44_3960_prove

theorem c3632_3960_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L3960 A op) := fun A op h => c44_3960_prove A op (c3632_44_prove A op h)
#print axioms c3632_3960_prove

theorem c44_3556_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3556 A op) := by
  intro A op h x y
  exact (h x y (op (op y x) y))
#print axioms c44_3556_prove

theorem c3632_3556_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L3556 A op) := fun A op h => c44_3556_prove A op (c3632_44_prove A op h)
#print axioms c3632_3556_prove

theorem c44_4542_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4542 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y z) (op z x) z)
#print axioms c44_4542_prove

theorem c3632_4542_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L4542 A op) := fun A op h => c44_4542_prove A op (c3632_44_prove A op h)
#print axioms c3632_4542_prove

theorem c44_4360_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4360 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v0 v2))
  exact (derived1 x (op y z) (op w z))
#print axioms c44_4360_prove

theorem c3632_4360_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L4360 A op) := fun A op h => c44_4360_prove A op (c3632_44_prove A op h)
#print axioms c3632_4360_prove

theorem c3632_1082_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L1082 A op) := by
  intro claim
  exact (by unfold L1082; decide : ¬ L1082 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_1082_disprove

theorem c3632_2640_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L2640 A op) := by
  intro claim
  exact (by unfold L2640; decide : ¬ L2640 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_2640_disprove

theorem c3632_2276_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L2276 A op) := by
  intro claim
  exact (by unfold L2276; decide : ¬ L2276 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_2276_disprove

theorem c3632_1942_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L1942 A op) := by
  intro claim
  exact (by unfold L1942; decide : ¬ L1942 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_1942_disprove
