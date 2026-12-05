import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L84 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x z)))
def L309 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y x))
def L310 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y y))
def L792 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w x) y)))
def L1612 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op w (op y u)))
def L2535 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y x) y)) z)
def L3256 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x (op y y)))
def L3266 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op y (op z z)))
def L3312 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x (op z y)))
def L3667 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) (op y x))
def L3732 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op x y))
def L4049 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w z)) x)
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

theorem c3266_3312_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3266 A op → L3312 A op) := by
  intro claim
  exact (by unfold L3312; decide : ¬ L3312 Bool m2) (claim Bool m2 (by unfold L3266; decide))
#print axioms c3266_3312_disprove

theorem c3266_4049_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3266 A op → L4049 A op) := by
  intro claim
  exact (by unfold L4049; decide : ¬ L4049 Bool m2) (claim Bool m2 (by unfold L3266; decide))
#print axioms c3266_4049_disprove

theorem c3266_2535_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3266 A op → L2535 A op) := by
  intro claim
  exact (by unfold L2535; decide : ¬ L2535 Bool m0) (claim Bool m0 (by unfold L3266; decide))
#print axioms c3266_2535_disprove

theorem c3266_3667_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3266 A op → L3667 A op) := by
  intro claim
  exact (by unfold L3667; decide : ¬ L3667 Bool m2) (claim Bool m2 (by unfold L3266; decide))
#print axioms c3266_3667_disprove

theorem c3266_84_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3266 A op → L84 A op) := by
  intro claim
  exact (by unfold L84; decide : ¬ L84 Bool m0) (claim Bool m0 (by unfold L3266; decide))
#print axioms c3266_84_disprove

theorem c3266_3256_prove : (∀ (A : Type) (op : A → A → A), L3266 A op → L3256 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3266_3256_prove

theorem c3266_792_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3266 A op → L792 A op) := by
  intro claim
  exact (by unfold L792; decide : ¬ L792 Bool m0) (claim Bool m0 (by unfold L3266; decide))
#print axioms c3266_792_disprove

theorem c3266_3732_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3266 A op → L3732 A op) := by
  intro claim
  exact (by unfold L3732; decide : ¬ L3732 Bool m2) (claim Bool m2 (by unfold L3266; decide))
#print axioms c3266_3732_disprove

theorem c3266_310_prove : (∀ (A : Type) (op : A → A → A), L3266 A op → L310 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op v1 v1)) = (op v0 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v0 v0) v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c3266_310_prove

theorem c3266_1612_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3266 A op → L1612 A op) := by
  intro claim
  exact (by unfold L1612; decide : ¬ L1612 Bool m0) (claim Bool m0 (by unfold L3266; decide))
#print axioms c3266_1612_disprove
