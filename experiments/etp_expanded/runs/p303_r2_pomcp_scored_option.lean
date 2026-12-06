import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L717 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op y y) y)))
def L1146 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x x)) x))
def L1176 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op y w)) y))
def L1571 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op x z)))
def L2442 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x x) x)) y)
def L2471 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y y) y)) z)
def L2479 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y z) x)) w)
def L2875 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op y y)) y) x)
def L2962 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) y) z)
def L3429 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op z (op w u)))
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

theorem c2479_2471_prove : (∀ (A : Type) (op : A → A → A), L2479 A op → L2471 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) v1))))
  exact (Eq.symm (derived1 x (op (op y y) y) z))
#print axioms c2479_2471_prove

theorem c2479_24_prove : (∀ (A : Type) (op : A → A → A), L2479 A op → L24 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) v1))))
  exact (Eq.symm (derived1 x x y))
#print axioms c2479_24_prove

theorem c2479_2442_prove : (∀ (A : Type) (op : A → A → A), L2479 A op → L2442 A op) := by
  intro A op h x y
  exact (h y x x x)
#print axioms c2479_2442_prove

theorem c2479_27_prove : (∀ (A : Type) (op : A → A → A), L2479 A op → L27 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) v1))))
  exact (Eq.symm (derived1 x y z))
#print axioms c2479_27_prove

theorem c2479_1146_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2479 A op → L1146 A op) := by
  intro claim
  exact (by unfold L1146; decide : ¬ L1146 Bool m3) (claim Bool m3 (by unfold L2479; decide))
#print axioms c2479_1146_disprove

theorem c2479_2875_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2479 A op → L2875 A op) := by
  intro claim
  exact (by unfold L2875; decide : ¬ L2875 Bool m3) (claim Bool m3 (by unfold L2479; decide))
#print axioms c2479_2875_disprove

theorem c2479_2962_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2479 A op → L2962 A op) := by
  intro claim
  exact (by unfold L2962; decide : ¬ L2962 Bool m3) (claim Bool m3 (by unfold L2479; decide))
#print axioms c2479_2962_disprove

theorem c2479_1571_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2479 A op → L1571 A op) := by
  intro claim
  exact (by unfold L1571; decide : ¬ L1571 Bool m3) (claim Bool m3 (by unfold L2479; decide))
#print axioms c2479_1571_disprove

theorem c2479_1176_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2479 A op → L1176 A op) := by
  intro claim
  exact (by unfold L1176; decide : ¬ L1176 Bool m3) (claim Bool m3 (by unfold L2479; decide))
#print axioms c2479_1176_disprove

theorem c27_2471_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L2471 A op) := by
  intro A op h x y z
  exact (h x (op (op y y) y) z)
#print axioms c27_2471_prove

theorem c2442_2471_prove : (∀ (A : Type) (op : A → A → A), L2442 A op → L2471 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 (op (op v0 v0) v0)) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op (op (op v0 (op (op v0 v0) v0)) (op v0 (op (op v0 v0) v0))) (op v0 (op (op v0 v0) v0))))))) (Eq.symm (h (op v0 (op (op v0 v0) v0)) v1)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (derived1 x (op (op y y) y)))) (Eq.symm (h x z)))))
#print axioms c2442_2471_prove

theorem c2479_3429_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2479 A op → L3429 A op) := by
  intro claim
  exact (by unfold L3429; decide : ¬ L3429 Bool m3) (claim Bool m3 (by unfold L2479; decide))
#print axioms c2479_3429_disprove

theorem c24_2471_prove : (∀ (A : Type) (op : A → A → A), L24 A op → L2471 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op v0 v0))))) (Eq.symm (h (op v0 v0) v1)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (derived1 x (op (op y y) y)))) (Eq.symm (h x z)))))
#print axioms c24_2471_prove

theorem c2479_717_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2479 A op → L717 A op) := by
  intro claim
  exact (by unfold L717; decide : ¬ L717 Bool m3) (claim Bool m3 (by unfold L2479; decide))
#print axioms c2479_717_disprove
