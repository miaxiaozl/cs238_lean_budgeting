import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L372 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) z)
def L373 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) w)
def L455 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z (op z y))))
def L773 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op y w) u)))
def L890 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op x y)))
def L902 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x z) (op w y)))
def L1673 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op z z) y))
def L2852 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op x y)) x) x)
def L3705 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) (op z w))
def L4328 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op z (op x y))
def L4674 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op x z) w)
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

theorem c4328_2852_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4328 A op → L2852 A op) := by
  intro claim
  exact (by unfold L2852; decide : ¬ L2852 Bool m0) (claim Bool m0 (by unfold L4328; decide))
#print axioms c4328_2852_disprove

theorem c4328_890_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4328 A op → L890 A op) := by
  intro claim
  exact (by unfold L890; decide : ¬ L890 Bool m0) (claim Bool m0 (by unfold L4328; decide))
#print axioms c4328_890_disprove

theorem c4328_902_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4328 A op → L902 A op) := by
  intro claim
  exact (by unfold L902; decide : ¬ L902 Bool m0) (claim Bool m0 (by unfold L4328; decide))
#print axioms c4328_902_disprove

theorem c4328_455_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4328 A op → L455 A op) := by
  intro claim
  exact (by unfold L455; decide : ¬ L455 Bool m0) (claim Bool m0 (by unfold L4328; decide))
#print axioms c4328_455_disprove

theorem c4328_773_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4328 A op → L773 A op) := by
  intro claim
  exact (by unfold L773; decide : ¬ L773 Bool m0) (claim Bool m0 (by unfold L4328; decide))
#print axioms c4328_773_disprove

theorem c4328_1673_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4328 A op → L1673 A op) := by
  intro claim
  exact (by unfold L1673; decide : ¬ L1673 Bool m0) (claim Bool m0 (by unfold L4328; decide))
#print axioms c4328_1673_disprove

theorem c373_4674_prove : (∀ (A : Type) (op : A → A → A), L373 A op → L4674 A op) := by
  intro A op h w x y z
  have derived4 : ∀ v0 v1 v2 v3 v4 v5 : A, (op (op v0 v1) v2) = (op (op v3 v4) v5) := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (h v2 v0 v0 v1)) (h v5 v0 v3 v4))
  exact (derived4 x y z x z w)
#print axioms c373_4674_prove

theorem c41_4674_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4674 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 (op x y) z (op x z) w)
#print axioms c41_4674_prove

theorem c373_3705_prove : (∀ (A : Type) (op : A → A → A), L373 A op → L3705 A op) := by
  intro A op h w x y z
  exact (h (op z w) x y z)
#print axioms c373_3705_prove

theorem c41_3705_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3705 A op) := by
  intro A op h w x y z
  exact (h x (op y z) (op z w))
#print axioms c41_3705_prove
