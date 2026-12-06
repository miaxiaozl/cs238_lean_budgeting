import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L209 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) y)
def L216 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) z)
def L419 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op y (op y x))))
def L920 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y y) (op y y)))
def L1163 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y x)) x))
def L1535 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z (op x x)))
def L2094 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) x) (op z y))
def L2478 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y z) x)) z)
def L2811 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op z y)) w)
def L3041 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) w) z)
def L4261 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op z w) w) u)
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

theorem c2478_24_prove : (∀ (A : Type) (op : A → A → A), L2478 A op → L24 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v0)) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op hole v0)) v2)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h v0 (op v1 (op (op v0 v2) v1)) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v0)))) (derived1 v0 (op v1 (op (op v0 v0) v1)) v2))
  exact (Eq.symm (derived3 x x y))
#print axioms c2478_24_prove

theorem c2478_216_prove : (∀ (A : Type) (op : A → A → A), L2478 A op → L216 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v0)) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op hole v0)) v2)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h v0 (op v1 (op (op v0 v2) v1)) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v0)))) (derived1 v0 (op v1 (op (op v0 v0) v1)) v2))
  exact (Eq.symm (derived3 x (op y z) z))
#print axioms c2478_216_prove

theorem c2478_209_prove : (∀ (A : Type) (op : A → A → A), L2478 A op → L209 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v0)) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op hole v0)) v2)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h v0 (op v1 (op (op v0 v2) v1)) v2)))
  exact (Eq.symm (derived1 x y y))
#print axioms c2478_209_prove

theorem c2478_419_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2478 A op → L419 A op) := by
  intro claim
  exact (by unfold L419; decide : ¬ L419 Bool m3) (claim Bool m3 (by unfold L2478; decide))
#print axioms c2478_419_disprove

theorem c2478_1163_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2478 A op → L1163 A op) := by
  intro claim
  exact (by unfold L1163; decide : ¬ L1163 Bool m3) (claim Bool m3 (by unfold L2478; decide))
#print axioms c2478_1163_disprove

theorem c2478_3041_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2478 A op → L3041 A op) := by
  intro claim
  exact (by unfold L3041; decide : ¬ L3041 Bool m3) (claim Bool m3 (by unfold L2478; decide))
#print axioms c2478_3041_disprove

theorem c2478_920_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2478 A op → L920 A op) := by
  intro claim
  exact (by unfold L920; decide : ¬ L920 Bool m3) (claim Bool m3 (by unfold L2478; decide))
#print axioms c2478_920_disprove

theorem c2478_2811_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2478 A op → L2811 A op) := by
  intro claim
  exact (by unfold L2811; decide : ¬ L2811 Bool m3) (claim Bool m3 (by unfold L2478; decide))
#print axioms c2478_2811_disprove

theorem c2478_4261_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2478 A op → L4261 A op) := by
  intro claim
  exact (by unfold L4261; decide : ¬ L4261 Bool m3) (claim Bool m3 (by unfold L2478; decide))
#print axioms c2478_4261_disprove

theorem c2478_1535_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2478 A op → L1535 A op) := by
  intro claim
  exact (by unfold L1535; decide : ¬ L1535 Bool m3) (claim Bool m3 (by unfold L2478; decide))
#print axioms c2478_1535_disprove

theorem c2478_2094_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2478 A op → L2094 A op) := by
  intro claim
  exact (by unfold L2094; decide : ¬ L2094 Bool m3) (claim Bool m3 (by unfold L2478; decide))
#print axioms c2478_2094_disprove
