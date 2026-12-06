import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L156 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op x x))
def L342 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x x))
def L393 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) w)
def L2459 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y x) y)) x)
def L2704 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op x z)) z)
def L3401 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op y y)))
def L3991 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op x x)) w)
def L4021 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op y w)) u)
def L4528 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op y y) y)
def L4634 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) x) = (op (op x z) w)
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

theorem c4528_156_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4528 A op → L156 A op) := by
  intro claim
  exact (by unfold L156; decide : ¬ L156 Bool m0) (claim Bool m0 (by unfold L4528; decide))
#print axioms c4528_156_disprove

theorem c4528_2704_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4528 A op → L2704 A op) := by
  intro claim
  exact (by unfold L2704; decide : ¬ L2704 Bool m0) (claim Bool m0 (by unfold L4528; decide))
#print axioms c4528_2704_disprove

theorem c4528_2459_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4528 A op → L2459 A op) := by
  intro claim
  exact (by unfold L2459; decide : ¬ L2459 Bool m0) (claim Bool m0 (by unfold L4528; decide))
#print axioms c4528_2459_disprove

theorem c46_3401_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3401 A op) := by
  intro A op h x y z
  exact (h (op y (op y y)) x y z)
#print axioms c46_3401_prove

theorem c44_4634_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4634 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 (op x y) x (op x z) w)
#print axioms c44_4634_prove

theorem c44_4021_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4021 A op) := by
  intro A op h u w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z (op y w)) u)
#print axioms c44_4021_prove

theorem c46_4021_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4021 A op) := by
  intro A op h u w x y z
  exact (h u x y (op z (op y w)))
#print axioms c46_4021_prove

theorem c393_4021_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L4021 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v2 v0 v1 v0))) (h v4 (op v1 v0) v2 v3))
  exact (derived2 x y z (op y w) u)
#print axioms c393_4021_prove

theorem c44_342_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L342 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op x x))
#print axioms c44_342_prove

theorem c393_3991_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L3991 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v2 v0 v1 v0))) (h v4 (op v1 v0) v2 v3))
  exact (derived2 x y z (op x x) w)
#print axioms c393_3991_prove

theorem c393_3401_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L3401 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v1 v0) v3 v2))
  exact (derived6 x y z (op y (op y y)))
#print axioms c393_3401_prove

theorem c393_4634_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L4634 A op) := by
  intro A op h w x y z
  exact (h w (op x y) x z)
#print axioms c393_4634_prove

theorem c393_342_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L342 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v1 v0) v3 v2))
  exact (derived6 x y z (op x x))
#print axioms c393_342_prove

theorem c46_4634_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4634 A op) := by
  intro A op h w x y z
  exact (h w (op x y) x (op x z))
#print axioms c46_4634_prove

theorem c46_342_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L342 A op) := by
  intro A op h x y z
  exact (h (op x x) x y z)
#print axioms c46_342_prove

theorem c44_3991_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3991 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z (op x x)) w)
#print axioms c44_3991_prove

theorem c46_3991_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3991 A op) := by
  intro A op h w x y z
  exact (h w x y (op z (op x x)))
#print axioms c46_3991_prove

theorem c44_3401_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3401 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op y (op y y)))
#print axioms c44_3401_prove
