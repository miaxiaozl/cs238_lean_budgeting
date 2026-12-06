import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L186 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x x))
def L360 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x x) y)
def L404 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) z)
def L1058 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y (op z x)) w))
def L1327 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y y) y) z))
def L1876 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) (op z y))
def L2441 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x (op (op x x) x)) x)
def L2684 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z y)) y)
def L2775 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x y)) y)
def L3661 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x x) (op y x))
def L4239 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z z) w) z)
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

theorem c4239_360_prove : (∀ (A : Type) (op : A → A → A), L4239 A op → L360 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x x (op x x) y)
#print axioms c4239_360_prove

theorem c360_3661_prove : (∀ (A : Type) (op : A → A → A), L360 A op → L3661 A op) := by
  intro A op h x y
  exact (h x (op y x))
#print axioms c360_3661_prove

theorem c4239_3661_prove : (∀ (A : Type) (op : A → A → A), L4239 A op → L3661 A op) := fun A op h => c360_3661_prove A op (c4239_360_prove A op h)
#print axioms c4239_3661_prove

theorem c4239_404_prove : (∀ (A : Type) (op : A → A → A), L4239 A op → L404 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y (op z z) z)
#print axioms c4239_404_prove

theorem c4239_46_prove : (∀ (A : Type) (op : A → A → A), L4239 A op → L46 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z w)
#print axioms c4239_46_prove

theorem c4239_2441_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4239 A op → L2441 A op) := by
  intro claim
  exact (by unfold L2441; decide : ¬ L2441 Bool m0) (claim Bool m0 (by unfold L4239; decide))
#print axioms c4239_2441_disprove

theorem c4239_1876_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4239 A op → L1876 A op) := by
  intro claim
  exact (by unfold L1876; decide : ¬ L1876 Bool m0) (claim Bool m0 (by unfold L4239; decide))
#print axioms c4239_1876_disprove

theorem c404_3661_prove : (∀ (A : Type) (op : A → A → A), L404 A op → L3661 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x x (op x x) (op y x))
#print axioms c404_3661_prove

theorem c46_3661_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3661 A op) := by
  intro A op h x y
  exact (h (op y x) x x (op x x))
#print axioms c46_3661_prove

theorem c4239_186_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4239 A op → L186 A op) := by
  intro claim
  exact (by unfold L186; decide : ¬ L186 Bool m0) (claim Bool m0 (by unfold L4239; decide))
#print axioms c4239_186_disprove

theorem c4239_1327_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4239 A op → L1327 A op) := by
  intro claim
  exact (by unfold L1327; decide : ¬ L1327 Bool m0) (claim Bool m0 (by unfold L4239; decide))
#print axioms c4239_1327_disprove

theorem c4239_1058_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4239 A op → L1058 A op) := by
  intro claim
  exact (by unfold L1058; decide : ¬ L1058 Bool m0) (claim Bool m0 (by unfold L4239; decide))
#print axioms c4239_1058_disprove

theorem c4239_2684_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4239 A op → L2684 A op) := by
  intro claim
  exact (by unfold L2684; decide : ¬ L2684 Bool m0) (claim Bool m0 (by unfold L4239; decide))
#print axioms c4239_2684_disprove

theorem c4239_2775_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4239 A op → L2775 A op) := by
  intro claim
  exact (by unfold L2775; decide : ¬ L2775 Bool m0) (claim Bool m0 (by unfold L4239; decide))
#print axioms c4239_2775_disprove
