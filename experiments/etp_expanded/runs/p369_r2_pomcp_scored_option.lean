import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L324 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x z))
def L328 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z x))
def L1741 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z x) w))
def L2185 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) y) (op y w))
def L3327 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op x z)))
def L3338 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op z (op w y)))
def L3826 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z z) (op y w))
def L3936 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z x)) z)
def L3993 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op x y)) y)
def L4044 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w y)) x)
def L4164 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op y y) x) x)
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

theorem c3936_3338_prove : (∀ (A : Type) (op : A → A → A), L3936 A op → L3338 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z (op w y)))
#print axioms c3936_3338_prove

theorem c3936_42_prove : (∀ (A : Type) (op : A → A → A), L3936 A op → L42 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y z)
#print axioms c3936_42_prove

theorem c42_3327_prove : (∀ (A : Type) (op : A → A → A), L42 A op → L3327 A op) := by
  intro A op h x y z
  exact (h x y (op z (op x z)))
#print axioms c42_3327_prove

theorem c3936_3327_prove : (∀ (A : Type) (op : A → A → A), L3936 A op → L3327 A op) := fun A op h => c42_3327_prove A op (c3936_42_prove A op h)
#print axioms c3936_3327_prove

theorem c3936_328_prove : (∀ (A : Type) (op : A → A → A), L3936 A op → L328 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z x))
#print axioms c3936_328_prove

theorem c3936_324_prove : (∀ (A : Type) (op : A → A → A), L3936 A op → L324 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op x z))
#print axioms c3936_324_prove

theorem c328_3327_prove : (∀ (A : Type) (op : A → A → A), L328 A op → L3327 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z (op x z)))
#print axioms c328_3327_prove

theorem c3936_2185_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3936 A op → L2185 A op) := by
  intro claim
  exact (by unfold L2185; decide : ¬ L2185 Bool m0) (claim Bool m0 (by unfold L3936; decide))
#print axioms c3936_2185_disprove

theorem c42_3338_prove : (∀ (A : Type) (op : A → A → A), L42 A op → L3338 A op) := by
  intro A op h w x y z
  exact (h x y (op z (op w y)))
#print axioms c42_3338_prove

theorem c3936_1741_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3936 A op → L1741 A op) := by
  intro claim
  exact (by unfold L1741; decide : ¬ L1741 Bool m0) (claim Bool m0 (by unfold L3936; decide))
#print axioms c3936_1741_disprove

theorem c324_3327_prove : (∀ (A : Type) (op : A → A → A), L324 A op → L3327 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z (op x z)))
#print axioms c324_3327_prove

theorem c3936_3993_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3936 A op → L3993 A op) := by
  intro claim
  exact (by unfold L3993; decide : ¬ L3993 Bool m12) (claim Bool m12 (by unfold L3936; decide))
#print axioms c3936_3993_disprove

theorem c3936_3826_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3936 A op → L3826 A op) := by
  intro claim
  exact (by unfold L3826; decide : ¬ L3826 Bool m12) (claim Bool m12 (by unfold L3936; decide))
#print axioms c3936_3826_disprove

theorem c3936_4044_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3936 A op → L4044 A op) := by
  intro claim
  exact (by unfold L4044; decide : ¬ L4044 Bool m12) (claim Bool m12 (by unfold L3936; decide))
#print axioms c3936_4044_disprove

theorem c324_3338_prove : (∀ (A : Type) (op : A → A → A), L324 A op → L3338 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z (op w y)))
#print axioms c324_3338_prove

theorem c3936_4164_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3936 A op → L4164 A op) := by
  intro claim
  exact (by unfold L4164; decide : ¬ L4164 Bool m12) (claim Bool m12 (by unfold L3936; decide))
#print axioms c3936_4164_disprove
