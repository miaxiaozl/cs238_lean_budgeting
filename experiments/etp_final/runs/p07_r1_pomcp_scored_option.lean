import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L643 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op (op y y) y)))
def L1770 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op x w) w))
def L2184 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) (op y z))
def L2210 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) z) (op w w))
def L3005 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z y)) w) w)
def L3139 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) x) x) x)
def L3142 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) x) y) x)
def L3145 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) x) z) x)
def L3262 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y (op y y)))
def L4293 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op y (op y x))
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

theorem c3145_643_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3145 A op → L643 A op) := by
  intro claim
  exact (by unfold L643; decide : ¬ L643 Bool m2) (claim Bool m2 (by unfold L3145; decide))
#print axioms c3145_643_disprove

theorem c3145_25_prove : (∀ (A : Type) (op : A → A → A), L3145 A op → L25 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 : A, (op (op v0 v1) v0) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole v1) v0)) (Eq.symm (h v0 v0 (op (op v0 v0) v0))))) (Eq.symm (h v0 (op (op v0 v0) v0) v1)))
  exact (Eq.symm (derived2 x y))
#print axioms c3145_25_prove

theorem c3145_3142_prove : (∀ (A : Type) (op : A → A → A), L3145 A op → L3142 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c3145_3142_prove

theorem c3145_4293_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3145 A op → L4293 A op) := by
  intro claim
  exact (by unfold L4293; decide : ¬ L4293 Bool m2) (claim Bool m2 (by unfold L3145; decide))
#print axioms c3145_4293_disprove

theorem c3145_2210_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3145 A op → L2210 A op) := by
  intro claim
  exact (by unfold L2210; decide : ¬ L2210 Bool m2) (claim Bool m2 (by unfold L3145; decide))
#print axioms c3145_2210_disprove

theorem c3145_2184_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3145 A op → L2184 A op) := by
  intro claim
  exact (by unfold L2184; decide : ¬ L2184 Bool m2) (claim Bool m2 (by unfold L3145; decide))
#print axioms c3145_2184_disprove

theorem c3145_1770_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3145 A op → L1770 A op) := by
  intro claim
  exact (by unfold L1770; decide : ¬ L1770 Bool m2) (claim Bool m2 (by unfold L3145; decide))
#print axioms c3145_1770_disprove

theorem c3145_20_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3145 A op → L20 A op) := by
  intro claim
  exact (by unfold L20; decide : ¬ L20 Bool m2) (claim Bool m2 (by unfold L3145; decide))
#print axioms c3145_20_disprove

theorem c3145_3139_prove : (∀ (A : Type) (op : A → A → A), L3145 A op → L3139 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3145_3139_prove

theorem c3145_3005_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3145 A op → L3005 A op) := by
  intro claim
  exact (by unfold L3005; decide : ¬ L3005 Bool m2) (claim Bool m2 (by unfold L3145; decide))
#print axioms c3145_3005_disprove

theorem c3145_3262_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3145 A op → L3262 A op) := by
  intro claim
  exact (by unfold L3262; decide : ¬ L3262 Bool m10) (claim Bool m10 (by unfold L3145; decide))
#print axioms c3145_3262_disprove
