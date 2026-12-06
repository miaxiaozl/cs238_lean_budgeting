import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L29 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) y)
def L939 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y z) (op w y)))
def L1113 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op x y)) y))
def L1276 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x x) x) y))
def L1289 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op x y) y) y))
def L1304 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x z) z) y))
def L2461 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y x) y)) z)
def L2937 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op y x)) x) y)
def L3387 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x (op z x)))
def L4180 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) y) z)
def L4230 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) y) y)
def L4253 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) z) y)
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

theorem c1304_1276_prove : (∀ (A : Type) (op : A → A → A), L1304 A op → L1276 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c1304_1276_prove

theorem c1304_1289_prove : (∀ (A : Type) (op : A → A → A), L1304 A op → L1289 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c1304_1289_prove

theorem c1304_1113_prove : (∀ (A : Type) (op : A → A → A), L1304 A op → L1113 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op (op v1 (op (op (op v1 v2) v2) v3)) v0)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op (op hole (op (op (op v1 v2) v2) v3)) v0))) (Eq.symm (h v1 v3 v2)))) (Eq.symm (h v3 v0 (op (op (op v1 v2) v2) v3))))
  have derived3 : ∀ v0 v1 : A, (op v0 (op v1 v0)) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v0))) (Eq.symm (h v1 v1 v0)))) (derived1 v0 v1 v0 v1))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived3 y (op y (op x y)))) (derived3 y x))))
#print axioms c1304_1113_prove

theorem c1304_939_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1304 A op → L939 A op) := by
  intro claim
  exact (by unfold L939; decide : ¬ L939 Bool m6) (claim Bool m6 (by unfold L1304; decide))
#print axioms c1304_939_disprove

theorem c29_1113_prove : (∀ (A : Type) (op : A → A → A), L29 A op → L1113 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op v1 v0)) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v0))) (Eq.symm (h v0 v1)))) (Eq.symm (h v1 (op v1 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived1 y (op y (op x y)))) (derived1 y x))))
#print axioms c29_1113_prove

theorem c1304_4230_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1304 A op → L4230 A op) := by
  intro claim
  exact (by unfold L4230; decide : ¬ L4230 Bool m6) (claim Bool m6 (by unfold L1304; decide))
#print axioms c1304_4230_disprove

theorem c1304_4253_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1304 A op → L4253 A op) := by
  intro claim
  exact (by unfold L4253; decide : ¬ L4253 Bool m6) (claim Bool m6 (by unfold L1304; decide))
#print axioms c1304_4253_disprove

theorem c1304_4180_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1304 A op → L4180 A op) := by
  intro claim
  exact (by unfold L4180; decide : ¬ L4180 Bool m6) (claim Bool m6 (by unfold L1304; decide))
#print axioms c1304_4180_disprove

theorem c1304_2937_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1304 A op → L2937 A op) := by
  intro claim
  exact (by unfold L2937; decide : ¬ L2937 Bool m6) (claim Bool m6 (by unfold L1304; decide))
#print axioms c1304_2937_disprove

theorem c1304_3387_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1304 A op → L3387 A op) := by
  intro claim
  exact (by unfold L3387; decide : ¬ L3387 Bool m6) (claim Bool m6 (by unfold L1304; decide))
#print axioms c1304_3387_disprove

theorem c1304_2461_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1304 A op → L2461 A op) := by
  intro claim
  exact (by unfold L2461; decide : ¬ L2461 Bool m6) (claim Bool m6 (by unfold L1304; decide))
#print axioms c1304_2461_disprove
