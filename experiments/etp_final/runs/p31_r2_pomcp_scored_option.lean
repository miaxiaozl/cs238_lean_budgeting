import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L397 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z x) w)
def L406 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) x)
def L704 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op x x) y)))
def L1271 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op (op y z) w) y))
def L1677 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op z w) y))
def L1853 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y x)) (op z x))
def L2510 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x y) z)) y)
def L2636 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) w)) w)
def L2780 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x z)) z)
def L3234 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) y) z)
def L4246 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) x) u)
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

theorem c4246_1853_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4246 A op → L1853 A op) := by
  intro claim
  exact (by unfold L1853; decide : ¬ L1853 Bool m0) (claim Bool m0 (by unfold L4246; decide))
#print axioms c4246_1853_disprove

theorem c4246_42_prove : (∀ (A : Type) (op : A → A → A), L4246 A op → L42 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v0 v2 v0)))
  exact (derived1 x y z)
#print axioms c4246_42_prove

theorem c4246_406_prove : (∀ (A : Type) (op : A → A → A), L4246 A op → L406 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v3 v0 v0 v1 v0)))) (Eq.symm (h v2 v0 v3 v4 (op v0 v0))))
  exact (Eq.symm (derived2 z w x x y))
#print axioms c4246_406_prove

theorem c4246_397_prove : (∀ (A : Type) (op : A → A → A), L4246 A op → L397 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v3 v0 v0 v1 v0)))) (Eq.symm (h v2 v0 v3 v4 (op v0 v0))))
  exact (Eq.symm (derived2 z x w x y))
#print axioms c4246_397_prove

theorem c4246_1271_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4246 A op → L1271 A op) := by
  intro claim
  exact (by unfold L1271; decide : ¬ L1271 Bool m0) (claim Bool m0 (by unfold L4246; decide))
#print axioms c4246_1271_disprove

theorem c4246_2780_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4246 A op → L2780 A op) := by
  intro claim
  exact (by unfold L2780; decide : ¬ L2780 Bool m0) (claim Bool m0 (by unfold L4246; decide))
#print axioms c4246_2780_disprove

theorem c4246_2510_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4246 A op → L2510 A op) := by
  intro claim
  exact (by unfold L2510; decide : ¬ L2510 Bool m0) (claim Bool m0 (by unfold L4246; decide))
#print axioms c4246_2510_disprove

theorem c4246_3234_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4246 A op → L3234 A op) := by
  intro claim
  exact (by unfold L3234; decide : ¬ L3234 Bool m0) (claim Bool m0 (by unfold L4246; decide))
#print axioms c4246_3234_disprove

theorem c4246_2636_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4246 A op → L2636 A op) := by
  intro claim
  exact (by unfold L2636; decide : ¬ L2636 Bool m0) (claim Bool m0 (by unfold L4246; decide))
#print axioms c4246_2636_disprove

theorem c4246_704_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4246 A op → L704 A op) := by
  intro claim
  exact (by unfold L704; decide : ¬ L704 Bool m0) (claim Bool m0 (by unfold L4246; decide))
#print axioms c4246_704_disprove

theorem c4246_1677_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4246 A op → L1677 A op) := by
  intro claim
  exact (by unfold L1677; decide : ¬ L1677 Bool m0) (claim Bool m0 (by unfold L4246; decide))
#print axioms c4246_1677_disprove
