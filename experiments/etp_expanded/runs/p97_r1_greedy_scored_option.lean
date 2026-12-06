import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L358 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w u))
def L437 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op y (op x y))))
def L690 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op z y) x)))
def L891 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) (op x z)))
def L3121 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) y) z) w)
def L3183 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) x) y) w)
def L3189 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) x) w) y)
def L3645 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w z) z))
def L3657 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op w u) u))
def L4470 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op (op x x) y)
def L4540 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op z x) x)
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

theorem c4540_3189_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4540 A op → L3189 A op) := by
  intro claim
  exact (by unfold L3189; decide : ¬ L3189 Bool m0) (claim Bool m0 (by unfold L4540; decide))
#print axioms c4540_3189_disprove

theorem c4540_891_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4540 A op → L891 A op) := by
  intro claim
  exact (by unfold L891; decide : ¬ L891 Bool m0) (claim Bool m0 (by unfold L4540; decide))
#print axioms c4540_891_disprove

theorem c4540_437_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4540 A op → L437 A op) := by
  intro claim
  exact (by unfold L437; decide : ¬ L437 Bool m0) (claim Bool m0 (by unfold L4540; decide))
#print axioms c4540_437_disprove

theorem c4540_3121_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4540 A op → L3121 A op) := by
  intro claim
  exact (by unfold L3121; decide : ¬ L3121 Bool m0) (claim Bool m0 (by unfold L4540; decide))
#print axioms c4540_3121_disprove

theorem c4540_690_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4540 A op → L690 A op) := by
  intro claim
  exact (by unfold L690; decide : ¬ L690 Bool m0) (claim Bool m0 (by unfold L4540; decide))
#print axioms c4540_690_disprove

theorem c4540_3183_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4540 A op → L3183 A op) := by
  intro claim
  exact (by unfold L3183; decide : ¬ L3183 Bool m0) (claim Bool m0 (by unfold L4540; decide))
#print axioms c4540_3183_disprove

theorem c3645_3657_prove : (∀ (A : Type) (op : A → A → A), L3645 A op → L3657 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z (op (op w u) u))
#print axioms c3645_3657_prove

theorem c3645_4470_prove : (∀ (A : Type) (op : A → A → A), L3645 A op → L4470 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x (op y y) (op x x) y)
#print axioms c3645_4470_prove

theorem c358_3657_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L3657 A op) := by
  intro A op h u w x y z
  exact (h u (op w u) x y z)
#print axioms c358_3657_prove

theorem c358_4470_prove : (∀ (A : Type) (op : A → A → A), L358 A op → L4470 A op) := by
  intro A op h x y
  exact (Eq.symm (h y y (op x x) y x))
#print axioms c358_4470_prove

theorem c46_3657_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3657 A op) := by
  intro A op h u w x y z
  exact (h (op (op w u) u) x y z)
#print axioms c46_3657_prove

theorem c46_4470_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4470 A op) := by
  intro A op h x y
  exact (h y x (op y y) (op x x))
#print axioms c46_4470_prove
