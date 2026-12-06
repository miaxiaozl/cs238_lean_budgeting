import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L10 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y x))
def L104 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) x))
def L105 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) y))
def L106 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y x) z))
def L210 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y x)) z)
def L2104 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) y) (op z y))
def L2178 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) (op x x))
def L2234 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op u z))
def L3021 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z z)) w) z)
def L3106 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y x) x) y) y)
def L3288 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z (op x x)))
def L3757 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y x) (op z w))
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

theorem c106_10_prove : (∀ (A : Type) (op : A → A → A), L106 A op → L10 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op v1 v0)) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h (op v1 v0) v0 v0)))) (Eq.symm (h v0 v1 (op (op v0 (op v1 v0)) v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c106_10_prove

theorem c106_105_prove : (∀ (A : Type) (op : A → A → A), L106 A op → L105 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c106_105_prove

theorem c106_104_prove : (∀ (A : Type) (op : A → A → A), L106 A op → L104 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c106_104_prove

theorem c106_3288_disprove : ¬ (∀ (A : Type) (op : A → A → A), L106 A op → L3288 A op) := by
  intro claim
  exact (by unfold L3288; decide : ¬ L3288 Bool m4) (claim Bool m4 (by unfold L106; decide))
#print axioms c106_3288_disprove

theorem c106_2178_disprove : ¬ (∀ (A : Type) (op : A → A → A), L106 A op → L2178 A op) := by
  intro claim
  exact (by unfold L2178; decide : ¬ L2178 Bool m4) (claim Bool m4 (by unfold L106; decide))
#print axioms c106_2178_disprove

theorem c106_2234_disprove : ¬ (∀ (A : Type) (op : A → A → A), L106 A op → L2234 A op) := by
  intro claim
  exact (by unfold L2234; decide : ¬ L2234 Bool m4) (claim Bool m4 (by unfold L106; decide))
#print axioms c106_2234_disprove

theorem c106_3021_disprove : ¬ (∀ (A : Type) (op : A → A → A), L106 A op → L3021 A op) := by
  intro claim
  exact (by unfold L3021; decide : ¬ L3021 Bool m4) (claim Bool m4 (by unfold L106; decide))
#print axioms c106_3021_disprove

theorem c106_2104_disprove : ¬ (∀ (A : Type) (op : A → A → A), L106 A op → L2104 A op) := by
  intro claim
  exact (by unfold L2104; decide : ¬ L2104 Bool m4) (claim Bool m4 (by unfold L106; decide))
#print axioms c106_2104_disprove

theorem c106_3106_disprove : ¬ (∀ (A : Type) (op : A → A → A), L106 A op → L3106 A op) := by
  intro claim
  exact (by unfold L3106; decide : ¬ L3106 Bool m4) (claim Bool m4 (by unfold L106; decide))
#print axioms c106_3106_disprove

theorem c106_210_disprove : ¬ (∀ (A : Type) (op : A → A → A), L106 A op → L210 A op) := by
  intro claim
  exact (by unfold L210; decide : ¬ L210 Bool m4) (claim Bool m4 (by unfold L106; decide))
#print axioms c106_210_disprove

theorem c106_3757_disprove : ¬ (∀ (A : Type) (op : A → A → A), L106 A op → L3757 A op) := by
  intro claim
  exact (by unfold L3757; decide : ¬ L3757 Bool m4) (claim Bool m4 (by unfold L106; decide))
#print axioms c106_3757_disprove
