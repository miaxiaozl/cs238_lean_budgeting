import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L26 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) y)
def L2038 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) x) (op y y))
def L2068 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) y) (op z z))
def L3019 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z z)) w) x)
def L3139 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) x) x) x)
def L3147 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) x) z) z)
def L3452 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op u z)))
def L3775 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) (op y w))
def L3831 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z z) (op w x))
def L4218 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) z) z)
def L4376 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op w (op z y))
def L4575 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w w) w)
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

theorem c3147_3775_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3147 A op → L3775 A op) := by
  intro claim
  exact (by unfold L3775; decide : ¬ L3775 Bool m6) (claim Bool m6 (by unfold L3147; decide))
#print axioms c3147_3775_disprove

theorem c3147_4218_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3147 A op → L4218 A op) := by
  intro claim
  exact (by unfold L4218; decide : ¬ L4218 Bool m6) (claim Bool m6 (by unfold L3147; decide))
#print axioms c3147_4218_disprove

theorem c3147_26_prove : (∀ (A : Type) (op : A → A → A), L3147 A op → L26 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v0 v0) v0 v1)))) (Eq.symm (h v1 (op v0 v0) v1)))
  have derived4 : ∀ v0 v1 : A, (op (op v0 v1) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole v1) v1)) (derived1 v0 v0))) (Eq.symm (h v0 v0 v1)))
  exact (Eq.symm (derived4 x y))
#print axioms c3147_26_prove

theorem c3147_3139_prove : (∀ (A : Type) (op : A → A → A), L3147 A op → L3139 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3147_3139_prove

theorem c3147_4376_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3147 A op → L4376 A op) := by
  intro claim
  exact (by unfold L4376; decide : ¬ L4376 Bool m6) (claim Bool m6 (by unfold L3147; decide))
#print axioms c3147_4376_disprove

theorem c3147_3019_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3147 A op → L3019 A op) := by
  intro claim
  exact (by unfold L3019; decide : ¬ L3019 Bool m6) (claim Bool m6 (by unfold L3147; decide))
#print axioms c3147_3019_disprove

theorem c3147_4575_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3147 A op → L4575 A op) := by
  intro claim
  exact (by unfold L4575; decide : ¬ L4575 Bool m6) (claim Bool m6 (by unfold L3147; decide))
#print axioms c3147_4575_disprove

theorem c3147_3831_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3147 A op → L3831 A op) := by
  intro claim
  exact (by unfold L3831; decide : ¬ L3831 Bool m6) (claim Bool m6 (by unfold L3147; decide))
#print axioms c3147_3831_disprove

theorem c3147_3452_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3147 A op → L3452 A op) := by
  intro claim
  exact (by unfold L3452; decide : ¬ L3452 Bool m6) (claim Bool m6 (by unfold L3147; decide))
#print axioms c3147_3452_disprove
