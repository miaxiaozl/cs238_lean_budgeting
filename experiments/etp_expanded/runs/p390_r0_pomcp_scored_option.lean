import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L158 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op x z))
def L161 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op y z))
def L428 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op x (op x z))))
def L622 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op (op y y) x)))
def L674 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op x z) z)))
def L785 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op z z) w)))
def L1453 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op y (op x z)))
def L3931 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op y z)) y)
def L4141 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) y) x)
def L4156 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y x) x) z)
def L4281 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x x)) = (op y (op z w))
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

theorem c1453_3931_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1453 A op → L3931 A op) := by
  intro claim
  exact (by unfold L3931; decide : ¬ L3931 Bool m3) (claim Bool m3 (by unfold L1453; decide))
#print axioms c1453_3931_disprove

theorem c1453_785_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1453 A op → L785 A op) := by
  intro claim
  exact (by unfold L785; decide : ¬ L785 Bool m3) (claim Bool m3 (by unfold L1453; decide))
#print axioms c1453_785_disprove

theorem c1453_428_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1453 A op → L428 A op) := by
  intro claim
  exact (by unfold L428; decide : ¬ L428 Bool m3) (claim Bool m3 (by unfold L1453; decide))
#print axioms c1453_428_disprove

theorem c1453_4156_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1453 A op → L4156 A op) := by
  intro claim
  exact (by unfold L4156; decide : ¬ L4156 Bool m3) (claim Bool m3 (by unfold L1453; decide))
#print axioms c1453_4156_disprove

theorem c158_4141_prove : (∀ (A : Type) (op : A → A → A), L158 A op → L4141 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op (op v0 v1) v2)) = (op v0 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v0 v1) v2))) (Eq.symm (h v0 v1 v0)))) (Eq.symm (h (op v0 v1) (op v0 v0) v2)))
  have derived2 : ∀ v0 v1 v2 : A, (op (op (op v0 v1) v2) v0) = (op v0 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op v0 v1) v2) hole)) (Eq.symm (h v0 v1 v0)))) (Eq.symm (h (op v0 v1) v2 (op v0 v0))))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v0 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0)))) (derived1 v0 v1 (op v0 v0)))
  exact (Eq.trans (Eq.trans rfl (Eq.symm (derived3 x y))) (Eq.symm (Eq.trans (Eq.trans rfl (derived2 x z y)) (Eq.symm (derived3 x z)))))
#print axioms c158_4141_prove

theorem c1453_622_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1453 A op → L622 A op) := by
  intro claim
  exact (by unfold L622; decide : ¬ L622 Bool m3) (claim Bool m3 (by unfold L1453; decide))
#print axioms c1453_622_disprove

theorem c1453_674_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1453 A op → L674 A op) := by
  intro claim
  exact (by unfold L674; decide : ¬ L674 Bool m3) (claim Bool m3 (by unfold L1453; decide))
#print axioms c1453_674_disprove

theorem c1453_4281_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1453 A op → L4281 A op) := by
  intro claim
  exact (by unfold L4281; decide : ¬ L4281 Bool m3) (claim Bool m3 (by unfold L1453; decide))
#print axioms c1453_4281_disprove
