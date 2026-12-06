import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L88 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y z)))
def L1483 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op x (op y z)))
def L2243 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x (op y x))) x)
def L2442 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x x) x)) y)
def L2448 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op x y) x)) z)
def L2487 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y z) z)) w)
def L2841 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w u)) x)
def L3435 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op y x)))
def L3592 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x z) z))
def L4202 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z x) z) w)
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

theorem c2487_27_prove : (∀ (A : Type) (op : A → A → A), L2487 A op → L27 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h (op (op v0 v0) v0) v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x y z))
#print axioms c2487_27_prove

theorem c27_2243_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L2243 A op) := by
  intro A op h x y
  exact (h x (op x (op y x)) x)
#print axioms c27_2243_prove

theorem c2487_2243_prove : (∀ (A : Type) (op : A → A → A), L2487 A op → L2243 A op) := fun A op h => c27_2243_prove A op (c2487_27_prove A op h)
#print axioms c2487_2243_prove

theorem c2487_2448_prove : (∀ (A : Type) (op : A → A → A), L2487 A op → L2448 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h (op (op v0 v0) v0) v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x (op (op x y) x) z))
#print axioms c2487_2448_prove

theorem c2487_2442_prove : (∀ (A : Type) (op : A → A → A), L2487 A op → L2442 A op) := by
  intro A op h x y
  exact (h y x x x)
#print axioms c2487_2442_prove

theorem c2487_24_prove : (∀ (A : Type) (op : A → A → A), L2487 A op → L24 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h (op (op v0 v0) v0) v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x x y))
#print axioms c2487_24_prove

theorem c2487_3435_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2487 A op → L3435 A op) := by
  intro claim
  exact (by unfold L3435; decide : ¬ L3435 Bool m3) (claim Bool m3 (by unfold L2487; decide))
#print axioms c2487_3435_disprove

theorem c2487_88_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2487 A op → L88 A op) := by
  intro claim
  exact (by unfold L88; decide : ¬ L88 Bool m3) (claim Bool m3 (by unfold L2487; decide))
#print axioms c2487_88_disprove

theorem c2487_4202_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2487 A op → L4202 A op) := by
  intro claim
  exact (by unfold L4202; decide : ¬ L4202 Bool m3) (claim Bool m3 (by unfold L2487; decide))
#print axioms c2487_4202_disprove

theorem c2487_2841_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2487 A op → L2841 A op) := by
  intro claim
  exact (by unfold L2841; decide : ¬ L2841 Bool m3) (claim Bool m3 (by unfold L2487; decide))
#print axioms c2487_2841_disprove

theorem c2487_3592_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2487 A op → L3592 A op) := by
  intro claim
  exact (by unfold L3592; decide : ¬ L3592 Bool m3) (claim Bool m3 (by unfold L2487; decide))
#print axioms c2487_3592_disprove

theorem c24_2243_prove : (∀ (A : Type) (op : A → A → A), L24 A op → L2243 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op v0 v0))))) (Eq.symm (h (op v0 v0) v1)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (derived1 x (op x (op y x))))) (Eq.symm (h x x)))))
#print axioms c24_2243_prove

theorem c2442_2243_prove : (∀ (A : Type) (op : A → A → A), L2442 A op → L2243 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 (op (op v0 v0) v0)) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op (op (op v0 (op (op v0 v0) v0)) (op v0 (op (op v0 v0) v0))) (op v0 (op (op v0 v0) v0))))))) (Eq.symm (h (op v0 (op (op v0 v0) v0)) v1)))
  have derived2 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (derived1 v0 v1)))) (Eq.symm (h v0 v2)))
  exact (Eq.symm (derived2 x (op x (op y x)) x))
#print axioms c2442_2243_prove

theorem c2487_1483_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2487 A op → L1483 A op) := by
  intro claim
  exact (by unfold L1483; decide : ¬ L1483 Bool m3) (claim Bool m3 (by unfold L2487; decide))
#print axioms c2487_1483_disprove
