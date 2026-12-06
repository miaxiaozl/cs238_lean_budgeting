import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L31 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) x)
def L357 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w w))
def L623 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op (op y y) y)))
def L1595 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op z y)))
def L1819 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w z) w))
def L2211 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) z) (op w u))
def L2761 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op z z)) x)
def L3146 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) x) z) y)
def L3365 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op z (op x w)))
def L4159 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y x) y) z)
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

theorem c2761_31_prove : (∀ (A : Type) (op : A → A → A), L2761 A op → L31 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v0 v0) v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.symm (derived1 y x))
#print axioms c2761_31_prove

theorem c2761_1595_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2761 A op → L1595 A op) := by
  intro claim
  exact (by unfold L1595; decide : ¬ L1595 Bool m2) (claim Bool m2 (by unfold L2761; decide))
#print axioms c2761_1595_disprove

theorem c2761_2211_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2761 A op → L2211 A op) := by
  intro claim
  exact (by unfold L2211; decide : ¬ L2211 Bool m2) (claim Bool m2 (by unfold L2761; decide))
#print axioms c2761_2211_disprove

theorem c2761_623_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2761 A op → L623 A op) := by
  intro claim
  exact (by unfold L623; decide : ¬ L623 Bool m2) (claim Bool m2 (by unfold L2761; decide))
#print axioms c2761_623_disprove

theorem c2761_1819_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2761 A op → L1819 A op) := by
  intro claim
  exact (by unfold L1819; decide : ¬ L1819 Bool m2) (claim Bool m2 (by unfold L2761; decide))
#print axioms c2761_1819_disprove

theorem c2761_357_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2761 A op → L357 A op) := by
  intro claim
  exact (by unfold L357; decide : ¬ L357 Bool m2) (claim Bool m2 (by unfold L2761; decide))
#print axioms c2761_357_disprove

theorem c2761_3146_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2761 A op → L3146 A op) := by
  intro claim
  exact (by unfold L3146; decide : ¬ L3146 Bool m2) (claim Bool m2 (by unfold L2761; decide))
#print axioms c2761_3146_disprove

theorem c2761_3365_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2761 A op → L3365 A op) := by
  intro claim
  exact (by unfold L3365; decide : ¬ L3365 Bool m2) (claim Bool m2 (by unfold L2761; decide))
#print axioms c2761_3365_disprove

theorem c2761_4159_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2761 A op → L4159 A op) := by
  intro claim
  exact (by unfold L4159; decide : ¬ L4159 Bool m2) (claim Bool m2 (by unfold L2761; decide))
#print axioms c2761_4159_disprove
