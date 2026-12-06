import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L324 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x z))
def L330 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z z))
def L736 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op z w) y)))
def L1746 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op z z) x))
def L2106 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) y) (op z w))
def L2329 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op x x))) z)
def L2911 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x y)) x) z)
def L3317 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op y (op x z)))
def L3800 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z x) (op w w))
def L3916 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op x x)) z)
def L4165 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op y y) x) y)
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

theorem c3916_3317_prove : (∀ (A : Type) (op : A → A → A), L3916 A op → L3317 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op y (op x z)))
#print axioms c3916_3317_prove

theorem c3916_324_prove : (∀ (A : Type) (op : A → A → A), L3916 A op → L324 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op x z))
#print axioms c3916_324_prove

theorem c3916_1746_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3916 A op → L1746 A op) := by
  intro claim
  exact (by unfold L1746; decide : ¬ L1746 Bool m0) (claim Bool m0 (by unfold L3916; decide))
#print axioms c3916_1746_disprove

theorem c3916_330_prove : (∀ (A : Type) (op : A → A → A), L3916 A op → L330 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op z z))
#print axioms c3916_330_prove

theorem c3916_42_prove : (∀ (A : Type) (op : A → A → A), L3916 A op → L42 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y z)
#print axioms c3916_42_prove

theorem c324_3317_prove : (∀ (A : Type) (op : A → A → A), L324 A op → L3317 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op y (op x z)))
#print axioms c324_3317_prove

theorem c3916_2329_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3916 A op → L2329 A op) := by
  intro claim
  exact (by unfold L2329; decide : ¬ L2329 Bool m0) (claim Bool m0 (by unfold L3916; decide))
#print axioms c3916_2329_disprove

theorem c42_3317_prove : (∀ (A : Type) (op : A → A → A), L42 A op → L3317 A op) := by
  intro A op h x y z
  exact (h x y (op y (op x z)))
#print axioms c42_3317_prove

theorem c330_3317_prove : (∀ (A : Type) (op : A → A → A), L330 A op → L3317 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op y (op x z)))
#print axioms c330_3317_prove

theorem c3916_2106_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3916 A op → L2106 A op) := by
  intro claim
  exact (by unfold L2106; decide : ¬ L2106 Bool m0) (claim Bool m0 (by unfold L3916; decide))
#print axioms c3916_2106_disprove

theorem c3916_2911_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3916 A op → L2911 A op) := by
  intro claim
  exact (by unfold L2911; decide : ¬ L2911 Bool m0) (claim Bool m0 (by unfold L3916; decide))
#print axioms c3916_2911_disprove

theorem c3916_736_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3916 A op → L736 A op) := by
  intro claim
  exact (by unfold L736; decide : ¬ L736 Bool m0) (claim Bool m0 (by unfold L3916; decide))
#print axioms c3916_736_disprove

theorem c3916_4165_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3916 A op → L4165 A op) := by
  intro claim
  exact (by unfold L4165; decide : ¬ L4165 Bool m12) (claim Bool m12 (by unfold L3916; decide))
#print axioms c3916_4165_disprove

theorem c3916_3800_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3916 A op → L3800 A op) := by
  intro claim
  exact (by unfold L3800; decide : ¬ L3800 Bool m12) (claim Bool m12 (by unfold L3916; decide))
#print axioms c3916_3800_disprove
