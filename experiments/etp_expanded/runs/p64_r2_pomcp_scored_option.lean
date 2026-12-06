import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L260 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) x) x)
def L267 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) y)
def L269 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) z) w)
def L1221 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w u)) u))
def L1750 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z w) x))
def L1921 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y x)) (op x x))
def L2050 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) x) (op x x))
def L2355 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z z))) x)
def L2523 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) z)) z)
def L2896 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x (op y z)) w) z)
def L3158 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) y) z) w)
def L4410 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op y y) z)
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

theorem c2896_260_prove : (∀ (A : Type) (op : A → A → A), L2896 A op → L260 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v3) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op v0 hole) v2) v3)) (Eq.symm (h v0 v1 v0 v3)))) (Eq.symm (h v2 v0 (op (op v1 (op v0 v3)) v0) v3)))
  exact (Eq.symm (derived2 x y x x))
#print axioms c2896_260_prove

theorem c2896_269_prove : (∀ (A : Type) (op : A → A → A), L2896 A op → L269 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v3) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op v0 hole) v2) v3)) (Eq.symm (h v0 v1 v0 v3)))) (Eq.symm (h v2 v0 (op (op v1 (op v0 v3)) v0) v3)))
  exact (Eq.symm (derived2 x y z w))
#print axioms c2896_269_prove

theorem c2896_4410_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2896 A op → L4410 A op) := by
  intro claim
  exact (by unfold L4410; decide : ¬ L4410 Bool m12) (claim Bool m12 (by unfold L2896; decide))
#print axioms c2896_4410_disprove

theorem c2896_2523_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2896 A op → L2523 A op) := by
  intro claim
  exact (by unfold L2523; decide : ¬ L2523 Bool m12) (claim Bool m12 (by unfold L2896; decide))
#print axioms c2896_2523_disprove

theorem c2896_2355_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2896 A op → L2355 A op) := by
  intro claim
  exact (by unfold L2355; decide : ¬ L2355 Bool m12) (claim Bool m12 (by unfold L2896; decide))
#print axioms c2896_2355_disprove

theorem c2896_3158_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2896 A op → L3158 A op) := by
  intro claim
  exact (by unfold L3158; decide : ¬ L3158 Bool m12) (claim Bool m12 (by unfold L2896; decide))
#print axioms c2896_3158_disprove

theorem c269_2050_prove : (∀ (A : Type) (op : A → A → A), L269 A op → L2050 A op) := by
  intro A op h x y
  exact (h (op x x) x y x)
#print axioms c269_2050_prove

theorem c2896_2050_prove : (∀ (A : Type) (op : A → A → A), L2896 A op → L2050 A op) := fun A op h => c269_2050_prove A op (c2896_269_prove A op h)
#print axioms c2896_2050_prove

theorem c2896_267_prove : (∀ (A : Type) (op : A → A → A), L2896 A op → L267 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v3) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op v0 hole) v2) v3)) (Eq.symm (h v0 v1 v0 v3)))) (Eq.symm (h v2 v0 (op (op v1 (op v0 v3)) v0) v3)))
  exact (Eq.symm (derived2 x y z y))
#print axioms c2896_267_prove

theorem c2896_1921_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2896 A op → L1921 A op) := by
  intro claim
  exact (by unfold L1921; decide : ¬ L1921 Bool m12) (claim Bool m12 (by unfold L2896; decide))
#print axioms c2896_1921_disprove

theorem c2896_1750_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2896 A op → L1750 A op) := by
  intro claim
  exact (by unfold L1750; decide : ¬ L1750 Bool m12) (claim Bool m12 (by unfold L2896; decide))
#print axioms c2896_1750_disprove

theorem c267_2050_prove : (∀ (A : Type) (op : A → A → A), L267 A op → L2050 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 v1)))) (Eq.symm (h (op v0 v2) v1 v2)))
  have derived5 : ∀ v0 v1 v2 v3 : A, v0 = (op (op (op v0 v1) v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op (op v0 v1) v2) v1 v3))
  exact (derived5 x y x (op x x))
#print axioms c267_2050_prove

theorem c2896_1221_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2896 A op → L1221 A op) := by
  intro claim
  exact (by unfold L1221; decide : ¬ L1221 Bool m12) (claim Bool m12 (by unfold L2896; decide))
#print axioms c2896_1221_disprove
