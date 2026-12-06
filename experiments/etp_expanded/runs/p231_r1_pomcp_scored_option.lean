import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L164 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z z))
def L1074 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op x x)) z))
def L1393 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z z) z) z))
def L1678 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op z w) z))
def L1722 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op (op x y) y))
def L1958 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op x x))
def L2203 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op z x))
def L2537 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y x) z)) y)
def L2877 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y y)) y) z)
def L3874 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x (op y z)) y)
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

theorem c2877_1393_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2877 A op → L1393 A op) := by
  intro claim
  exact (by unfold L1393; decide : ¬ L1393 Bool m12) (claim Bool m12 (by unfold L2877; decide))
#print axioms c2877_1393_disprove

theorem c2877_1958_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2877 A op → L1958 A op) := by
  intro claim
  exact (by unfold L1958; decide : ¬ L1958 Bool m12) (claim Bool m12 (by unfold L2877; decide))
#print axioms c2877_1958_disprove

theorem c2877_1722_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2877 A op → L1722 A op) := by
  intro claim
  exact (by unfold L1722; decide : ¬ L1722 Bool m12) (claim Bool m12 (by unfold L2877; decide))
#print axioms c2877_1722_disprove

theorem c2877_2203_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2877 A op → L2203 A op) := by
  intro claim
  exact (by unfold L2203; decide : ¬ L2203 Bool m12) (claim Bool m12 (by unfold L2877; decide))
#print axioms c2877_2203_disprove

theorem c4_1678_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1678 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op (op z w) z)))) (Eq.symm (h x y)))))
#print axioms c4_1678_prove

theorem c2877_1074_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2877 A op → L1074 A op) := by
  intro claim
  exact (by unfold L1074; decide : ¬ L1074 Bool m12) (claim Bool m12 (by unfold L2877; decide))
#print axioms c2877_1074_disprove

theorem c2877_2537_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2877 A op → L2537 A op) := by
  intro claim
  exact (by unfold L2537; decide : ¬ L2537 Bool m12) (claim Bool m12 (by unfold L2877; decide))
#print axioms c2877_2537_disprove

theorem c27_1678_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1678 A op) := by
  intro A op h w x y z
  exact (h x y (op (op z w) z))
#print axioms c27_1678_prove

theorem c164_1678_prove : (∀ (A : Type) (op : A → A → A), L164 A op → L1678 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v2 v2 v2)))) (Eq.symm (h v0 v1 (op v2 v2))))
  exact (Eq.symm (derived1 x y (op (op z w) z)))
#print axioms c164_1678_prove

theorem c4_3874_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3874 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (Eq.symm (h x (op y z))))) (Eq.symm (h x y)))))
#print axioms c4_3874_prove
