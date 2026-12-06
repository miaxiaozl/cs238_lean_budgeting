import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L120 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) x))
def L146 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) x))
def L748 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op x z) x)))
def L1219 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w u)) z))
def L1307 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op x z) w) x))
def L1575 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op y z)))
def L3582 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x x) x))
def L3811 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op z y))
def L3923 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op x z)) w)
def L3996 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op x z)) x)
def L4612 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op y z) z)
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

theorem c1307_120_prove : (∀ (A : Type) (op : A → A → A), L1307 A op → L120 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v0 v1 (op v2 v0) v0)))) (Eq.symm (h (op (op (op v1 v0) v0) v1) v2 v0 v0)))
  exact (Eq.symm (derived1 y (op x z) x))
#print axioms c1307_120_prove

theorem c1307_748_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1307 A op → L748 A op) := by
  intro claim
  exact (by unfold L748; decide : ¬ L748 Bool m5) (claim Bool m5 (by unfold L1307; decide))
#print axioms c1307_748_disprove

theorem c1307_146_prove : (∀ (A : Type) (op : A → A → A), L1307 A op → L146 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v0 v1 (op v2 v0) v0)))) (Eq.symm (h (op (op (op v1 v0) v0) v1) v2 v0 v0)))
  exact (Eq.symm (derived1 y (op z w) x))
#print axioms c1307_146_prove

theorem c1307_3923_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1307 A op → L3923 A op) := by
  intro claim
  exact (by unfold L3923; decide : ¬ L3923 Bool m5) (claim Bool m5 (by unfold L1307; decide))
#print axioms c1307_3923_disprove

theorem c1307_3811_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1307 A op → L3811 A op) := by
  intro claim
  exact (by unfold L3811; decide : ¬ L3811 Bool m5) (claim Bool m5 (by unfold L1307; decide))
#print axioms c1307_3811_disprove

theorem c1307_19_prove : (∀ (A : Type) (op : A → A → A), L1307 A op → L19 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v0 v1 (op v2 v0) v0)))) (Eq.symm (h (op (op (op v1 v0) v0) v1) v2 v0 v0)))
  exact (Eq.symm (derived1 y z x))
#print axioms c1307_19_prove

theorem c1307_1575_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1307 A op → L1575 A op) := by
  intro claim
  exact (by unfold L1575; decide : ¬ L1575 Bool m5) (claim Bool m5 (by unfold L1307; decide))
#print axioms c1307_1575_disprove

theorem c1307_3582_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1307 A op → L3582 A op) := by
  intro claim
  exact (by unfold L3582; decide : ¬ L3582 Bool m5) (claim Bool m5 (by unfold L1307; decide))
#print axioms c1307_3582_disprove

theorem c1307_1219_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1307 A op → L1219 A op) := by
  intro claim
  exact (by unfold L1219; decide : ¬ L1219 Bool m5) (claim Bool m5 (by unfold L1307; decide))
#print axioms c1307_1219_disprove

theorem c1307_4612_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1307 A op → L4612 A op) := by
  intro claim
  exact (by unfold L4612; decide : ¬ L4612 Bool m5) (claim Bool m5 (by unfold L1307; decide))
#print axioms c1307_4612_disprove

theorem c1307_3996_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1307 A op → L3996 A op) := by
  intro claim
  exact (by unfold L3996; decide : ¬ L3996 Bool m5) (claim Bool m5 (by unfold L1307; decide))
#print axioms c1307_3996_disprove
