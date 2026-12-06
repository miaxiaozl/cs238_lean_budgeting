import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L53 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x y)))
def L324 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x z))
def L328 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z x))
def L337 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y z))
def L911 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y x) (op y z)))
def L1406 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) y) y))
def L1456 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op y (op y z)))
def L2008 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z z)) (op w u))
def L2164 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) x) (op x w))
def L2778 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x z)) x)
def L3998 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op x z)) z)
def L4286 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op x (op z x))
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

theorem c3998_337_prove : (∀ (A : Type) (op : A → A → A), L3998 A op → L337 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op x (op x x)) x) := h x y x
  have step1 : (op x (op x x)) = (op (op x (op x x)) x) := h x (op x x) x
  have step2 : (op x (op y x)) = (op (op x (op x x)) x) := h x (op y x) x
  have step3 : (op (op x (op x x)) x) = (op (op x (op y x)) x) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step4 : (op y (op y z)) = (op (op x (op y x)) x) := h y (op y z) x
  exact (Eq.trans (Eq.trans step0 step3) (Eq.symm step4))
#print axioms c3998_337_prove

theorem c3998_4286_prove : (∀ (A : Type) (op : A → A → A), L3998 A op → L4286 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x (op x y) (op z x))
#print axioms c3998_4286_prove

theorem c3998_1406_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3998 A op → L1406 A op) := by
  intro claim
  exact (by unfold L1406; decide : ¬ L1406 Bool m0) (claim Bool m0 (by unfold L3998; decide))
#print axioms c3998_1406_disprove

theorem c3998_328_prove : (∀ (A : Type) (op : A → A → A), L3998 A op → L328 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z x))
#print axioms c3998_328_prove

theorem c3998_324_prove : (∀ (A : Type) (op : A → A → A), L3998 A op → L324 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op x z))
#print axioms c3998_324_prove

theorem c328_4286_prove : (∀ (A : Type) (op : A → A → A), L328 A op → L4286 A op) := by
  intro A op h x y z
  exact (h x (op x y) z)
#print axioms c328_4286_prove

theorem c3998_2778_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3998 A op → L2778 A op) := by
  intro claim
  exact (by unfold L2778; decide : ¬ L2778 Bool m0) (claim Bool m0 (by unfold L3998; decide))
#print axioms c3998_2778_disprove

theorem c324_4286_prove : (∀ (A : Type) (op : A → A → A), L324 A op → L4286 A op) := by
  intro A op h x y z
  exact (Eq.symm (h x (op z x) y))
#print axioms c324_4286_prove

theorem c337_4286_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L4286 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op v0 (op v1 v0)) = (op v2 v0) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v2 v0 (op v0 v0))))
  have derived8 : ∀ v0 v1 v2 : A, (op v0 (op v0 v1)) = (op v0 (op v2 v0)) := fun v0 v1 v2 => (Eq.trans (Eq.symm (h v0 v0 v1)) (Eq.symm (derived2 v0 v2 v0)))
  exact (derived8 x y z)
#print axioms c337_4286_prove

theorem c3998_911_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3998 A op → L911 A op) := by
  intro claim
  exact (by unfold L911; decide : ¬ L911 Bool m0) (claim Bool m0 (by unfold L3998; decide))
#print axioms c3998_911_disprove

theorem c3998_53_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3998 A op → L53 A op) := by
  intro claim
  exact (by unfold L53; decide : ¬ L53 Bool m0) (claim Bool m0 (by unfold L3998; decide))
#print axioms c3998_53_disprove

theorem c3998_2008_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3998 A op → L2008 A op) := by
  intro claim
  exact (by unfold L2008; decide : ¬ L2008 Bool m0) (claim Bool m0 (by unfold L3998; decide))
#print axioms c3998_2008_disprove

theorem c3998_2164_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3998 A op → L2164 A op) := by
  intro claim
  exact (by unfold L2164; decide : ¬ L2164 Bool m0) (claim Bool m0 (by unfold L3998; decide))
#print axioms c3998_2164_disprove

theorem c3998_1456_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3998 A op → L1456 A op) := by
  intro claim
  exact (by unfold L1456; decide : ¬ L1456 Bool m0) (claim Bool m0 (by unfold L3998; decide))
#print axioms c3998_1456_disprove
