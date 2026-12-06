import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L23 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) x)
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L155 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y z))
def L1002 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op y w)))
def L1198 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w x)) y))
def L2039 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) x) (op y z))
def L2150 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) (op y z))
def L2239 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x (op x x))) y)
def L2611 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) z)) z)
def L2725 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op z z)) y)
def L3708 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y z) (op w z))
def L3791 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op y z))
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

theorem c2239_155_prove : (∀ (A : Type) (op : A → A → A), L2239 A op → L155 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 (op v0 (op v0 v0))) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op (op v0 (op v0 (op v0 v0))) (op (op v0 (op v0 (op v0 v0))) (op v0 (op v0 (op v0 v0))))))))) (Eq.symm (h (op v0 (op v0 (op v0 v0))) v1)))
  have derived3 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (derived1 v0 v1)))) (Eq.symm (h v0 v2)))
  exact (Eq.symm (derived3 x x (op y z)))
#print axioms c2239_155_prove

theorem c2239_23_prove : (∀ (A : Type) (op : A → A → A), L2239 A op → L23 A op) := by
  intro A op h x
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 (op v0 (op v0 v0))) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op (op v0 (op v0 (op v0 v0))) (op (op v0 (op v0 (op v0 v0))) (op v0 (op v0 (op v0 v0))))))))) (Eq.symm (h (op v0 (op v0 (op v0 v0))) v1)))
  have derived3 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (derived1 v0 v1)))) (Eq.symm (h v0 v2)))
  exact (Eq.symm (derived3 x x x))
#print axioms c2239_23_prove

theorem c2239_24_prove : (∀ (A : Type) (op : A → A → A), L2239 A op → L24 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 (op v0 (op v0 v0))) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op (op v0 (op v0 (op v0 v0))) (op (op v0 (op v0 (op v0 v0))) (op v0 (op v0 (op v0 v0))))))))) (Eq.symm (h (op v0 (op v0 (op v0 v0))) v1)))
  have derived3 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (derived1 v0 v1)))) (Eq.symm (h v0 v2)))
  exact (Eq.symm (derived3 x x y))
#print axioms c2239_24_prove

theorem c2239_1002_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2239 A op → L1002 A op) := by
  intro claim
  exact (by unfold L1002; decide : ¬ L1002 Bool m3) (claim Bool m3 (by unfold L2239; decide))
#print axioms c2239_1002_disprove

theorem c2239_2725_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2239 A op → L2725 A op) := by
  intro claim
  exact (by unfold L2725; decide : ¬ L2725 Bool m3) (claim Bool m3 (by unfold L2239; decide))
#print axioms c2239_2725_disprove

theorem c2239_3708_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2239 A op → L3708 A op) := by
  intro claim
  exact (by unfold L3708; decide : ¬ L3708 Bool m3) (claim Bool m3 (by unfold L2239; decide))
#print axioms c2239_3708_disprove

theorem c2239_2611_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2239 A op → L2611 A op) := by
  intro claim
  exact (by unfold L2611; decide : ¬ L2611 Bool m3) (claim Bool m3 (by unfold L2239; decide))
#print axioms c2239_2611_disprove

theorem c2239_2150_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2239 A op → L2150 A op) := by
  intro claim
  exact (by unfold L2150; decide : ¬ L2150 Bool m3) (claim Bool m3 (by unfold L2239; decide))
#print axioms c2239_2150_disprove

theorem c2239_1198_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2239 A op → L1198 A op) := by
  intro claim
  exact (by unfold L1198; decide : ¬ L1198 Bool m3) (claim Bool m3 (by unfold L2239; decide))
#print axioms c2239_1198_disprove

theorem c2239_2039_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2239 A op → L2039 A op) := by
  intro claim
  exact (by unfold L2039; decide : ¬ L2039 Bool m3) (claim Bool m3 (by unfold L2239; decide))
#print axioms c2239_2039_disprove

theorem c2239_3791_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2239 A op → L3791 A op) := by
  intro claim
  exact (by unfold L3791; decide : ¬ L3791 Bool m3) (claim Bool m3 (by unfold L2239; decide))
#print axioms c2239_3791_disprove
