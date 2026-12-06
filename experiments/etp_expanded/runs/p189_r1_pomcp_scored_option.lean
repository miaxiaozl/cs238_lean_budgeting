import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L249 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z z)) w)
def L351 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z y))
def L355 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w y))
def L407 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) y)
def L2089 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) x) (op x z))
def L2597 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z y) w)) y)
def L3438 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op y w)))
def L4117 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op x x) x) x)
def L4255 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) z) w)
def L4402 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op x z) y)
def L4502 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op z w) y)
def L4559 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w x) z)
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

theorem c4559_2597_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4559 A op → L2597 A op) := by
  intro claim
  exact (by unfold L2597; decide : ¬ L2597 Bool m0) (claim Bool m0 (by unfold L4559; decide))
#print axioms c4559_2597_disprove

theorem c4559_249_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4559 A op → L249 A op) := by
  intro claim
  exact (by unfold L249; decide : ¬ L249 Bool m0) (claim Bool m0 (by unfold L4559; decide))
#print axioms c4559_249_disprove

theorem c4559_3438_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4559 A op → L3438 A op) := by
  intro claim
  exact (by unfold L3438; decide : ¬ L3438 Bool m10) (claim Bool m10 (by unfold L4559; decide))
#print axioms c4559_3438_disprove

theorem c4559_2089_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4559 A op → L2089 A op) := by
  intro claim
  exact (by unfold L2089; decide : ¬ L2089 Bool m0) (claim Bool m0 (by unfold L4559; decide))
#print axioms c4559_2089_disprove

theorem c4559_4255_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4559 A op → L4255 A op) := by
  intro claim
  exact (by unfold L4255; decide : ¬ L4255 Bool m10) (claim Bool m10 (by unfold L4559; decide))
#print axioms c4559_4255_disprove

theorem c4559_4117_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4559 A op → L4117 A op) := by
  intro claim
  exact (by unfold L4117; decide : ¬ L4117 Bool m10) (claim Bool m10 (by unfold L4559; decide))
#print axioms c4559_4117_disprove

theorem c351_4402_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L4402 A op) := by
  intro A op h x y z
  exact (Eq.symm (h (op x z) y x))
#print axioms c351_4402_prove

theorem c355_4402_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L4402 A op) := by
  intro A op h x y z
  exact (Eq.symm (h x (op x z) y x))
#print axioms c355_4402_prove

theorem c355_4502_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L4502 A op) := by
  intro A op h w x y z
  exact (Eq.symm (h y (op z w) y x))
#print axioms c355_4502_prove

theorem c351_4502_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L4502 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v3 (op v3 v1) v2))
  exact (Eq.symm (derived6 (op z w) y x y))
#print axioms c351_4502_prove
