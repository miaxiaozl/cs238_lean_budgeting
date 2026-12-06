import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L260 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) x) x)
def L263 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) y) x)
def L266 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) x)
def L595 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op y z))))
def L1336 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) y) x))
def L1658 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op (op y y) y))
def L1967 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op z y))
def L2890 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) z) x)
def L2936 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op y x)) x) x)
def L3413 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op x x)))
def L3982 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op z z)) w)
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

theorem c2890_263_prove : (∀ (A : Type) (op : A → A → A), L2890 A op → L263 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op (op v0 v1) v1) v0) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op (op v0 hole) v1) v0)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 (op (op v1 (op v0 v0)) v0) v1)))
  exact (Eq.symm (derived1 x y))
#print axioms c2890_263_prove

theorem c2890_3982_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2890 A op → L3982 A op) := by
  intro claim
  exact (by unfold L3982; decide : ¬ L3982 Bool m10) (claim Bool m10 (by unfold L2890; decide))
#print axioms c2890_3982_disprove

theorem c2890_595_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2890 A op → L595 A op) := by
  intro claim
  exact (by unfold L595; decide : ¬ L595 Bool m10) (claim Bool m10 (by unfold L2890; decide))
#print axioms c2890_595_disprove

theorem c2890_1336_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2890 A op → L1336 A op) := by
  intro claim
  exact (by unfold L1336; decide : ¬ L1336 Bool m12) (claim Bool m12 (by unfold L2890; decide))
#print axioms c2890_1336_disprove

theorem c2890_2936_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2890 A op → L2936 A op) := by
  intro claim
  exact (by unfold L2936; decide : ¬ L2936 Bool m12) (claim Bool m12 (by unfold L2890; decide))
#print axioms c2890_2936_disprove

theorem c2890_1967_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2890 A op → L1967 A op) := by
  intro claim
  exact (by unfold L1967; decide : ¬ L1967 Bool m10) (claim Bool m10 (by unfold L2890; decide))
#print axioms c2890_1967_disprove

theorem c2890_1658_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2890 A op → L1658 A op) := by
  intro claim
  exact (by unfold L1658; decide : ¬ L1658 Bool m10) (claim Bool m10 (by unfold L2890; decide))
#print axioms c2890_1658_disprove

theorem c2890_3413_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2890 A op → L3413 A op) := by
  intro claim
  exact (by unfold L3413; decide : ¬ L3413 Bool m10) (claim Bool m10 (by unfold L2890; decide))
#print axioms c2890_3413_disprove
