import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L154 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y y))
def L155 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y z))
def L933 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y z) (op y w)))
def L1436 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y (op y z)))
def L2054 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) x) (op y y))
def L2506 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x y) y)) x)
def L2688 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z z)) y)
def L3561 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op y z) x))
def L3673 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op x y) (op z w))
def L3864 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x (op x y)) x)
def L3938 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z y)) x)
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

theorem c1436_24_prove : (∀ (A : Type) (op : A → A → A), L1436 A op → L24 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 (op v1 v1) v0)))) (Eq.symm (h v0 (op v1 v1) (op (op v1 v1) v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c1436_24_prove

theorem c1436_154_prove : (∀ (A : Type) (op : A → A → A), L1436 A op → L154 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 (op v1 v1) v0)))) (Eq.symm (h v0 (op v1 v1) (op (op v1 v1) v0))))
  exact (Eq.symm (derived1 x (op y y)))
#print axioms c1436_154_prove

theorem c1436_2506_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1436 A op → L2506 A op) := by
  intro claim
  exact (by unfold L2506; decide : ¬ L2506 Bool m3) (claim Bool m3 (by unfold L1436; decide))
#print axioms c1436_2506_disprove

theorem c1436_155_prove : (∀ (A : Type) (op : A → A → A), L1436 A op → L155 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 (op v1 v1) v0)))) (Eq.symm (h v0 (op v1 v1) (op (op v1 v1) v0))))
  exact (Eq.symm (derived1 x (op y z)))
#print axioms c1436_155_prove

theorem c1436_3864_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1436 A op → L3864 A op) := by
  intro claim
  exact (by unfold L3864; decide : ¬ L3864 Bool m3) (claim Bool m3 (by unfold L1436; decide))
#print axioms c1436_3864_disprove

theorem c1436_2688_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1436 A op → L2688 A op) := by
  intro claim
  exact (by unfold L2688; decide : ¬ L2688 Bool m3) (claim Bool m3 (by unfold L1436; decide))
#print axioms c1436_2688_disprove

theorem c1436_3561_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1436 A op → L3561 A op) := by
  intro claim
  exact (by unfold L3561; decide : ¬ L3561 Bool m3) (claim Bool m3 (by unfold L1436; decide))
#print axioms c1436_3561_disprove

theorem c1436_3673_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1436 A op → L3673 A op) := by
  intro claim
  exact (by unfold L3673; decide : ¬ L3673 Bool m3) (claim Bool m3 (by unfold L1436; decide))
#print axioms c1436_3673_disprove

theorem c1436_2054_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1436 A op → L2054 A op) := by
  intro claim
  exact (by unfold L2054; decide : ¬ L2054 Bool m3) (claim Bool m3 (by unfold L1436; decide))
#print axioms c1436_2054_disprove

theorem c1436_933_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1436 A op → L933 A op) := by
  intro claim
  exact (by unfold L933; decide : ¬ L933 Bool m3) (claim Bool m3 (by unfold L1436; decide))
#print axioms c1436_933_disprove

theorem c1436_3938_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1436 A op → L3938 A op) := by
  intro claim
  exact (by unfold L3938; decide : ¬ L3938 Bool m3) (claim Bool m3 (by unfold L1436; decide))
#print axioms c1436_3938_disprove
