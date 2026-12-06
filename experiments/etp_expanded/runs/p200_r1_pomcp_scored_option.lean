import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L320 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z z))
def L403 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) y)
def L484 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op x y))))
def L1534 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op y (op z w)))
def L2265 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op y x))) z)
def L2397 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op y w))) u)
def L3035 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) z) y)
def L3389 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x (op z z)))
def L4498 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op z z) y)
def L4622 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op z z) y)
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

theorem c3389_403_prove : (∀ (A : Type) (op : A → A → A), L3389 A op → L403 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 (op v2 v2)) v3))
  exact (derived7 x y (op z z) y)
#print axioms c3389_403_prove

theorem c403_4622_prove : (∀ (A : Type) (op : A → A → A), L403 A op → L4622 A op) := by
  intro A op h x y z
  exact (h (op x x) y z)
#print axioms c403_4622_prove

theorem c3389_4622_prove : (∀ (A : Type) (op : A → A → A), L3389 A op → L4622 A op) := fun A op h => c403_4622_prove A op (c3389_403_prove A op h)
#print axioms c3389_4622_prove

theorem c3389_44_prove : (∀ (A : Type) (op : A → A → A), L3389 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 (op v2 v2)) v3))
  exact (derived7 x y y z)
#print axioms c3389_44_prove

theorem c44_4498_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4498 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y y) (op z z) y)
#print axioms c44_4498_prove

theorem c3389_4498_prove : (∀ (A : Type) (op : A → A → A), L3389 A op → L4498 A op) := fun A op h => c44_4498_prove A op (c3389_44_prove A op h)
#print axioms c3389_4498_prove

theorem c3389_41_prove : (∀ (A : Type) (op : A → A → A), L3389 A op → L41 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 (op v2 v2)) v3))
  exact (derived7 x x y z)
#print axioms c3389_41_prove

theorem c41_320_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L320 A op) := by
  intro A op h x y z
  exact (h x y (op z z))
#print axioms c41_320_prove

theorem c3389_320_prove : (∀ (A : Type) (op : A → A → A), L3389 A op → L320 A op) := fun A op h => c41_320_prove A op (c3389_41_prove A op h)
#print axioms c3389_320_prove

theorem c41_4622_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4622 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 (op x x) y (op z z) y)
#print axioms c41_4622_prove

theorem c44_320_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L320 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x x y (op z z))
#print axioms c44_320_prove

theorem c41_4498_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4498 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y y) (op z z) y)
#print axioms c41_4498_prove

theorem c3389_2265_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3389 A op → L2265 A op) := by
  intro claim
  exact (by unfold L2265; decide : ¬ L2265 Bool m0) (claim Bool m0 (by unfold L3389; decide))
#print axioms c3389_2265_disprove

theorem c44_4622_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4622 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived2 (op x x) y (op z z))
#print axioms c44_4622_prove

theorem c3389_484_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3389 A op → L484 A op) := by
  intro claim
  exact (by unfold L484; decide : ¬ L484 Bool m0) (claim Bool m0 (by unfold L3389; decide))
#print axioms c3389_484_disprove

theorem c3389_3035_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3389 A op → L3035 A op) := by
  intro claim
  exact (by unfold L3035; decide : ¬ L3035 Bool m0) (claim Bool m0 (by unfold L3389; decide))
#print axioms c3389_3035_disprove

theorem c3389_2397_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3389 A op → L2397 A op) := by
  intro claim
  exact (by unfold L2397; decide : ¬ L2397 Bool m0) (claim Bool m0 (by unfold L3389; decide))
#print axioms c3389_2397_disprove

theorem c3389_1534_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3389 A op → L1534 A op) := by
  intro claim
  exact (by unfold L1534; decide : ¬ L1534 Bool m0) (claim Bool m0 (by unfold L3389; decide))
#print axioms c3389_1534_disprove
