import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L286 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) x)
def L731 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z z) x)))
def L1954 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y z)) (op w y))
def L2042 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) y) (op x z))
def L2159 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) z) (op w w))
def L2514 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) x)) y)
def L2540 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op y y) x)) x)
def L2659 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op x x)) x)
def L2964 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) z) x)
def L3974 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op z x)) w)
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

theorem c2540_3974_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2540 A op → L3974 A op) := by
  intro claim
  exact (by unfold L3974; decide : ¬ L3974 Bool m10) (claim Bool m10 (by unfold L2540; decide))
#print axioms c2540_3974_disprove

theorem c2540_1954_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2540 A op → L1954 A op) := by
  intro claim
  exact (by unfold L1954; decide : ¬ L1954 Bool m10) (claim Bool m10 (by unfold L2540; decide))
#print axioms c2540_1954_disprove

theorem c2540_2514_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2540 A op → L2514 A op) := by
  intro claim
  exact (by unfold L2514; decide : ¬ L2514 Bool m10) (claim Bool m10 (by unfold L2540; decide))
#print axioms c2540_2514_disprove

theorem c2540_2159_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2540 A op → L2159 A op) := by
  intro claim
  exact (by unfold L2159; decide : ¬ L2159 Bool m10) (claim Bool m10 (by unfold L2540; decide))
#print axioms c2540_2159_disprove

theorem c2540_2042_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2540 A op → L2042 A op) := by
  intro claim
  exact (by unfold L2042; decide : ¬ L2042 Bool m10) (claim Bool m10 (by unfold L2540; decide))
#print axioms c2540_2042_disprove

theorem c286_2964_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L2964 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op (op y (op y z)) z) x))
#print axioms c286_2964_prove

theorem c5_731_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L731 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op y hole))) (Eq.symm (h x (op z z))))) (Eq.symm (h (op y x) y))) (Eq.symm (h x y)))))
#print axioms c5_731_prove

theorem c34_2964_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2964 A op) := by
  intro A op h x y z
  exact (h x (op y (op y z)) z)
#print axioms c34_2964_prove

theorem c286_731_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L731 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op y hole))) (derived1 (op z z) x))) (derived1 y (op y x))) (derived1 y x))))
#print axioms c286_731_prove

theorem c286_2659_prove : (∀ (A : Type) (op : A → A → A), L286 A op → L2659 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0))))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 (op (op x y) (op x x)) x))
#print axioms c286_2659_prove

theorem c34_731_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L731 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op y hole))) (Eq.symm (h x z z)))) (derived1 y (op y x))) (derived1 y x))))
#print axioms c34_731_prove

theorem c34_2659_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2659 A op) := by
  intro A op h x y
  exact (h x (op x y) (op x x))
#print axioms c34_2659_prove

theorem c5_2659_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2659 A op) := by
  intro A op h x y
  exact (h x (op (op x y) (op x x)))
#print axioms c5_2659_prove

theorem c5_2964_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2964 A op) := by
  intro A op h x y z
  exact (h x (op (op y (op y z)) z))
#print axioms c5_2964_prove
