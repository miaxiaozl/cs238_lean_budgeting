import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L57 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op y z)))
def L161 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op y z))
def L1282 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x x) z) y))
def L1670 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op z y) z))
def L2152 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) (op z x))
def L2224 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op z z))
def L3027 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) x) w)
def L3227 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) x) x)
def L3674 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y x) (op x x))
def L3992 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op x y)) x)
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

theorem c57_27_prove : (∀ (A : Type) (op : A → A → A), L57 A op → L27 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v1 v0)))) (Eq.symm (h v0 v1 (op v1 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived1 (op x y) z)) (derived1 x y))))
#print axioms c57_27_prove

theorem c27_1670_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1670 A op) := by
  intro A op h x y z
  exact (h x y (op (op z y) z))
#print axioms c27_1670_prove

theorem c57_1670_prove : (∀ (A : Type) (op : A → A → A), L57 A op → L1670 A op) := fun A op h => c27_1670_prove A op (c57_27_prove A op h)
#print axioms c57_1670_prove

theorem c57_4_prove : (∀ (A : Type) (op : A → A → A), L57 A op → L4 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v1 v0)))) (Eq.symm (h v0 v1 (op v1 v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c57_4_prove

theorem c57_161_prove : (∀ (A : Type) (op : A → A → A), L57 A op → L161 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v1 v0)))) (Eq.symm (h v0 v1 (op v1 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived1 (op x y) (op y z))) (derived1 x y))))
#print axioms c57_161_prove

theorem c57_3674_disprove : ¬ (∀ (A : Type) (op : A → A → A), L57 A op → L3674 A op) := by
  intro claim
  exact (by unfold L3674; decide : ¬ L3674 Bool m12) (claim Bool m12 (by unfold L57; decide))
#print axioms c57_3674_disprove

theorem c4_1670_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1670 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op (op z y) z)))) (Eq.symm (h x y)))))
#print axioms c4_1670_prove

theorem c57_2152_disprove : ¬ (∀ (A : Type) (op : A → A → A), L57 A op → L2152 A op) := by
  intro claim
  exact (by unfold L2152; decide : ¬ L2152 Bool m12) (claim Bool m12 (by unfold L57; decide))
#print axioms c57_2152_disprove

theorem c57_2224_disprove : ¬ (∀ (A : Type) (op : A → A → A), L57 A op → L2224 A op) := by
  intro claim
  exact (by unfold L2224; decide : ¬ L2224 Bool m12) (claim Bool m12 (by unfold L57; decide))
#print axioms c57_2224_disprove

theorem c57_3227_disprove : ¬ (∀ (A : Type) (op : A → A → A), L57 A op → L3227 A op) := by
  intro claim
  exact (by unfold L3227; decide : ¬ L3227 Bool m12) (claim Bool m12 (by unfold L57; decide))
#print axioms c57_3227_disprove

theorem c57_3027_disprove : ¬ (∀ (A : Type) (op : A → A → A), L57 A op → L3027 A op) := by
  intro claim
  exact (by unfold L3027; decide : ¬ L3027 Bool m12) (claim Bool m12 (by unfold L57; decide))
#print axioms c57_3027_disprove

theorem c57_1282_disprove : ¬ (∀ (A : Type) (op : A → A → A), L57 A op → L1282 A op) := by
  intro claim
  exact (by unfold L1282; decide : ¬ L1282 Bool m12) (claim Bool m12 (by unfold L57; decide))
#print axioms c57_1282_disprove

theorem c57_3992_disprove : ¬ (∀ (A : Type) (op : A → A → A), L57 A op → L3992 A op) := by
  intro claim
  exact (by unfold L3992; decide : ¬ L3992 Bool m12) (claim Bool m12 (by unfold L57; decide))
#print axioms c57_3992_disprove
