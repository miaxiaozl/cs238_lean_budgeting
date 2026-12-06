import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L355 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w y))
def L399 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) y)
def L1126 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op y z)) y))
def L2451 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op x y) y)) z)
def L2762 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op z z)) y)
def L3120 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) y) z) z)
def L3475 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op (op x y) y))
def L3671 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x y) (op z y))
def L3798 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z x) (op w y))
def L4006 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y x)) y)
def L4560 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w x) w)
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

theorem c3798_3120_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3798 A op → L3120 A op) := by
  intro claim
  exact (by unfold L3120; decide : ¬ L3120 Bool m0) (claim Bool m0 (by unfold L3798; decide))
#print axioms c3798_3120_disprove

theorem c3798_3671_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3798 A op → L3671 A op) := by
  intro claim
  exact (by unfold L3671; decide : ¬ L3671 Bool m10) (claim Bool m10 (by unfold L3798; decide))
#print axioms c3798_3671_disprove

theorem c45_4006_prove : (∀ (A : Type) (op : A → A → A), L45 A op → L4006 A op) := by
  intro A op h x y z
  exact (h x y (op z (op y x)))
#print axioms c45_4006_prove

theorem c3798_2451_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3798 A op → L2451 A op) := by
  intro claim
  exact (by unfold L2451; decide : ¬ L2451 Bool m0) (claim Bool m0 (by unfold L3798; decide))
#print axioms c3798_2451_disprove

theorem c3798_3475_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3798 A op → L3475 A op) := by
  intro claim
  exact (by unfold L3475; decide : ¬ L3475 Bool m10) (claim Bool m10 (by unfold L3798; decide))
#print axioms c3798_3475_disprove

theorem c3798_4006_prove : (∀ (A : Type) (op : A → A → A), L3798 A op → L4006 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) (op v2 v3)) = (op (op v4 v1) v3) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v2 v3))) (Eq.symm (h v4 v0 v1 v0)))) (Eq.symm (h v2 (op v4 v1) v3 (op v0 v0))))
  have derived8 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v2 v0) v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived2 v0 v0 v0 v1 v2))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (derived8 (op y x) y z))) (Eq.symm (derived8 x y y)))))
#print axioms c3798_4006_prove

theorem c3798_4560_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3798 A op → L4560 A op) := by
  intro claim
  exact (by unfold L4560; decide : ¬ L4560 Bool m10) (claim Bool m10 (by unfold L3798; decide))
#print axioms c3798_4560_disprove

theorem c399_4006_prove : (∀ (A : Type) (op : A → A → A), L399 A op → L4006 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op z (op y x)))
#print axioms c399_4006_prove

theorem c3798_2762_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3798 A op → L2762 A op) := by
  intro claim
  exact (by unfold L2762; decide : ¬ L2762 Bool m0) (claim Bool m0 (by unfold L3798; decide))
#print axioms c3798_2762_disprove

theorem c3798_1126_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3798 A op → L1126 A op) := by
  intro claim
  exact (by unfold L1126; decide : ¬ L1126 Bool m0) (claim Bool m0 (by unfold L3798; decide))
#print axioms c3798_1126_disprove
