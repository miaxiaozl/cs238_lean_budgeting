import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L38 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x y)
def L330 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z z))
def L380 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) x)
def L1045 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op y x)) x))
def L1334 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) x) z))
def L2124 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) x) (op x x))
def L2145 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) (op x y))
def L2174 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) x) (op w y))
def L2320 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op z z))) z)
def L3454 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op u u)))
def L3806 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op y x))
def L3942 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z z)) x)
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

theorem c3942_2320_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3942 A op → L2320 A op) := by
  intro claim
  exact (by unfold L2320; decide : ¬ L2320 Bool m0) (claim Bool m0 (by unfold L3942; decide))
#print axioms c3942_2320_disprove

theorem c3942_380_prove : (∀ (A : Type) (op : A → A → A), L3942 A op → L380 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 : A, (op (op v0 v1) v0) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v0)) (derived1 v0 (op v0 v0) v1))) (Eq.symm (h v0 v2 v0)))
  exact (Eq.symm (derived6 x z y))
#print axioms c3942_380_prove

theorem c3942_330_prove : (∀ (A : Type) (op : A → A → A), L3942 A op → L330 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z z))
#print axioms c3942_330_prove

theorem c3942_38_prove : (∀ (A : Type) (op : A → A → A), L3942 A op → L38 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x x y)
#print axioms c3942_38_prove

theorem c3942_1045_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3942 A op → L1045 A op) := by
  intro claim
  exact (by unfold L1045; decide : ¬ L1045 Bool m0) (claim Bool m0 (by unfold L3942; decide))
#print axioms c3942_1045_disprove

theorem c3942_2124_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3942 A op → L2124 A op) := by
  intro claim
  exact (by unfold L2124; decide : ¬ L2124 Bool m0) (claim Bool m0 (by unfold L3942; decide))
#print axioms c3942_2124_disprove

theorem c3942_1334_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3942 A op → L1334 A op) := by
  intro claim
  exact (by unfold L1334; decide : ¬ L1334 Bool m0) (claim Bool m0 (by unfold L3942; decide))
#print axioms c3942_1334_disprove

theorem c3942_2145_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3942 A op → L2145 A op) := by
  intro claim
  exact (by unfold L2145; decide : ¬ L2145 Bool m0) (claim Bool m0 (by unfold L3942; decide))
#print axioms c3942_2145_disprove

theorem c3942_3454_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3942 A op → L3454 A op) := by
  intro claim
  exact (by unfold L3454; decide : ¬ L3454 Bool m12) (claim Bool m12 (by unfold L3942; decide))
#print axioms c3942_3454_disprove

theorem c3942_2174_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3942 A op → L2174 A op) := by
  intro claim
  exact (by unfold L2174; decide : ¬ L2174 Bool m0) (claim Bool m0 (by unfold L3942; decide))
#print axioms c3942_2174_disprove

theorem c3942_3806_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3942 A op → L3806 A op) := by
  intro claim
  exact (by unfold L3806; decide : ¬ L3806 Bool m12) (claim Bool m12 (by unfold L3942; decide))
#print axioms c3942_3806_disprove
