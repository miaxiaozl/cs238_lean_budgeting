import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L239 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) y)
def L314 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x z))
def L700 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op z w) z)))
def L1732 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op (op y y) y))
def L2067 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) y) (op z y))
def L3275 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x (op z y)))
def L3981 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z z)) z)
def L4099 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op y y) z) w)
def L4216 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) z) x)
def L4487 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op y z) z)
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

theorem c3981_4487_prove : (∀ (A : Type) (op : A → A → A), L3981 A op → L4487 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 (op v3 v3)) v3 v2))
  exact (derived7 x (op y y) (op y z) z)
#print axioms c3981_4487_prove

theorem c3981_314_prove : (∀ (A : Type) (op : A → A → A), L3981 A op → L314 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 (op v3 v3)) v3 v2))
  exact (derived7 x x y (op x z))
#print axioms c3981_314_prove

theorem c3981_41_prove : (∀ (A : Type) (op : A → A → A), L3981 A op → L41 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 (op v3 v3)) v3 v2))
  exact (derived7 x x y z)
#print axioms c3981_41_prove

theorem c314_3275_prove : (∀ (A : Type) (op : A → A → A), L314 A op → L3275 A op) := by
  intro A op h x y z
  exact (h x y (op z y))
#print axioms c314_3275_prove

theorem c3981_3275_prove : (∀ (A : Type) (op : A → A → A), L3981 A op → L3275 A op) := fun A op h => c314_3275_prove A op (c3981_314_prove A op h)
#print axioms c3981_3275_prove

theorem c41_4099_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4099 A op) := by
  intro A op h w x y z
  exact (h x (op (op y y) z) w)
#print axioms c41_4099_prove

theorem c3981_4099_prove : (∀ (A : Type) (op : A → A → A), L3981 A op → L4099 A op) := fun A op h => c41_4099_prove A op (c3981_41_prove A op h)
#print axioms c3981_4099_prove

theorem c3981_44_prove : (∀ (A : Type) (op : A → A → A), L3981 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 (op v1 (op v3 v3)) v3 v2))
  exact (derived7 x y y z)
#print axioms c3981_44_prove

theorem c44_4216_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4216 A op) := by
  intro A op h x y z
  exact (Eq.symm (h (op (op z y) z) x y))
#print axioms c44_4216_prove

theorem c3981_4216_prove : (∀ (A : Type) (op : A → A → A), L3981 A op → L4216 A op) := fun A op h => c44_4216_prove A op (c3981_44_prove A op h)
#print axioms c3981_4216_prove

theorem c3981_700_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3981 A op → L700 A op) := by
  intro claim
  exact (by unfold L700; decide : ¬ L700 Bool m0) (claim Bool m0 (by unfold L3981; decide))
#print axioms c3981_700_disprove

theorem c3981_1732_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3981 A op → L1732 A op) := by
  intro claim
  exact (by unfold L1732; decide : ¬ L1732 Bool m0) (claim Bool m0 (by unfold L3981; decide))
#print axioms c3981_1732_disprove

theorem c44_4099_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4099 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x x (op (op y y) z) w)
#print axioms c44_4099_prove

theorem c44_4487_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4487 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y y) (op y z) z)
#print axioms c44_4487_prove

theorem c41_4487_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4487 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y y) (op y z) z)
#print axioms c41_4487_prove

theorem c3981_2067_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3981 A op → L2067 A op) := by
  intro claim
  exact (by unfold L2067; decide : ¬ L2067 Bool m0) (claim Bool m0 (by unfold L3981; decide))
#print axioms c3981_2067_disprove

theorem c3981_239_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3981 A op → L239 A op) := by
  intro claim
  exact (by unfold L239; decide : ¬ L239 Bool m0) (claim Bool m0 (by unfold L3981; decide))
#print axioms c3981_239_disprove
