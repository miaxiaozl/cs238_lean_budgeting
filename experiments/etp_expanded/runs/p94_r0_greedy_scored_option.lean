import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L262 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) x) z)
def L325 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y x))
def L326 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y y))
def L494 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op z (op z w))))
def L729 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z y) z)))
def L1604 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op x y)))
def L1648 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op (op x y) y))
def L2183 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) (op y y))
def L2601 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z z) x)) x)
def L3316 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y (op x y)))
def L3449 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op w u)))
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

theorem c262_494_disprove : ¬ (∀ (A : Type) (op : A → A → A), L262 A op → L494 A op) := by
  intro claim
  exact (by unfold L494; decide : ¬ L494 Bool m12) (claim Bool m12 (by unfold L262; decide))
#print axioms c262_494_disprove

theorem c262_2183_disprove : ¬ (∀ (A : Type) (op : A → A → A), L262 A op → L2183 A op) := by
  intro claim
  exact (by unfold L2183; decide : ¬ L2183 Bool m12) (claim Bool m12 (by unfold L262; decide))
#print axioms c262_2183_disprove

theorem c262_1604_disprove : ¬ (∀ (A : Type) (op : A → A → A), L262 A op → L1604 A op) := by
  intro claim
  exact (by unfold L1604; decide : ¬ L1604 Bool m12) (claim Bool m12 (by unfold L262; decide))
#print axioms c262_1604_disprove

theorem c262_729_disprove : ¬ (∀ (A : Type) (op : A → A → A), L262 A op → L729 A op) := by
  intro claim
  exact (by unfold L729; decide : ¬ L729 Bool m12) (claim Bool m12 (by unfold L262; decide))
#print axioms c262_729_disprove

theorem c262_2601_disprove : ¬ (∀ (A : Type) (op : A → A → A), L262 A op → L2601 A op) := by
  intro claim
  exact (by unfold L2601; decide : ¬ L2601 Bool m12) (claim Bool m12 (by unfold L262; decide))
#print axioms c262_2601_disprove

theorem c262_3449_disprove : ¬ (∀ (A : Type) (op : A → A → A), L262 A op → L3449 A op) := by
  intro claim
  exact (by unfold L3449; decide : ¬ L3449 Bool m12) (claim Bool m12 (by unfold L262; decide))
#print axioms c262_3449_disprove

theorem c262_3316_prove : (∀ (A : Type) (op : A → A → A), L262 A op → L3316 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 (op v0 v2))))) (Eq.symm (h (op v0 v2) v0 v1)))
  exact (derived1 x y (op y (op x y)))
#print axioms c262_3316_prove

theorem c262_325_prove : (∀ (A : Type) (op : A → A → A), L262 A op → L325 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 (op v0 v2))))) (Eq.symm (h (op v0 v2) v0 v1)))
  exact (derived1 x y (op y x))
#print axioms c262_325_prove

theorem c262_326_prove : (∀ (A : Type) (op : A → A → A), L262 A op → L326 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 (op v0 v2))))) (Eq.symm (h (op v0 v2) v0 v1)))
  exact (derived1 x y (op y y))
#print axioms c262_326_prove

theorem c4_1648_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1648 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op (op x y) y)))) (Eq.symm (h x y)))))
#print axioms c4_1648_prove

theorem c4_3316_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3316 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op y (op x y)))))))
#print axioms c4_3316_prove

theorem c325_3316_prove : (∀ (A : Type) (op : A → A → A), L325 A op → L3316 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h y x)))) (Eq.symm (h x y)))))
#print axioms c325_3316_prove
