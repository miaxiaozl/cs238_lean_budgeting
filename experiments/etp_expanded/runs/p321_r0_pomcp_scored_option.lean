import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L373 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) w)
def L393 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) w)
def L503 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op x (op y x))))
def L531 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op z (op z w))))
def L857 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op y y)))
def L1344 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op y z) w) x))
def L1830 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w u) u))
def L2092 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) x) (op y z))
def L3701 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) (op y w))
def L4627 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) y) = (op (op z w) w)
def L4662 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) y) = (op (op y z) w)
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

theorem c4627_1344_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4627 A op → L1344 A op) := by
  intro claim
  exact (by unfold L1344; decide : ¬ L1344 Bool m0) (claim Bool m0 (by unfold L4627; decide))
#print axioms c4627_1344_disprove

theorem c41_4662_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4662 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 (op x y) y (op y z) w)
#print axioms c41_4662_prove

theorem c393_3701_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L3701 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v2 v0 v1 v0))) (h v4 (op v1 v0) v2 v3))
  exact (derived2 x x y z (op y w))
#print axioms c393_3701_prove

theorem c393_4662_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L4662 A op) := by
  intro A op h w x y z
  exact (h w (op x y) y z)
#print axioms c393_4662_prove

theorem c4627_503_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4627 A op → L503 A op) := by
  intro claim
  exact (by unfold L503; decide : ¬ L503 Bool m0) (claim Bool m0 (by unfold L4627; decide))
#print axioms c4627_503_disprove

theorem c4627_857_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4627 A op → L857 A op) := by
  intro claim
  exact (by unfold L857; decide : ¬ L857 Bool m0) (claim Bool m0 (by unfold L4627; decide))
#print axioms c4627_857_disprove

theorem c4627_1830_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4627 A op → L1830 A op) := by
  intro claim
  exact (by unfold L1830; decide : ¬ L1830 Bool m0) (claim Bool m0 (by unfold L4627; decide))
#print axioms c4627_1830_disprove

theorem c373_4662_prove : (∀ (A : Type) (op : A → A → A), L373 A op → L4662 A op) := by
  intro A op h w x y z
  have derived4 : ∀ v0 v1 v2 v3 v4 v5 : A, (op (op v0 v1) v2) = (op (op v3 v4) v5) := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (h v2 v0 v0 v1)) (h v5 v0 v3 v4))
  exact (derived4 x y y y z w)
#print axioms c373_4662_prove

theorem c4627_531_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4627 A op → L531 A op) := by
  intro claim
  exact (by unfold L531; decide : ¬ L531 Bool m0) (claim Bool m0 (by unfold L4627; decide))
#print axioms c4627_531_disprove

theorem c4627_2092_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4627 A op → L2092 A op) := by
  intro claim
  exact (by unfold L2092; decide : ¬ L2092 Bool m0) (claim Bool m0 (by unfold L4627; decide))
#print axioms c4627_2092_disprove

theorem c41_3701_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3701 A op) := by
  intro A op h w x y z
  exact (h x (op y z) (op y w))
#print axioms c41_3701_prove

theorem c373_3701_prove : (∀ (A : Type) (op : A → A → A), L373 A op → L3701 A op) := by
  intro A op h w x y z
  exact (h (op y w) x y z)
#print axioms c373_3701_prove
