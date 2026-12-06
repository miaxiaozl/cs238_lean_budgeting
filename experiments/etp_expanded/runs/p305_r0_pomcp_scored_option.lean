import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L11 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y y))
def L26 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) y)
def L680 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op (op y y) y)))
def L1081 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x (op x z)) w))
def L1466 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z (op y y)))
def L2847 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op (op x (op x x)) x) x)
def L2850 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op x x)) y) y)
def L3568 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op (op z x) w))
def L3611 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op y w) x))
def L3870 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x (op y y)) x)
def L3878 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y (op x x)) y)
def L4475 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op x z) x)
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

theorem c2850_2847_prove : (∀ (A : Type) (op : A → A → A), L2850 A op → L2847 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c2850_2847_prove

theorem c2850_4475_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2850 A op → L4475 A op) := by
  intro claim
  exact (by unfold L4475; decide : ¬ L4475 Bool m6) (claim Bool m6 (by unfold L2850; decide))
#print axioms c2850_4475_disprove

theorem c2850_1081_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2850 A op → L1081 A op) := by
  intro claim
  exact (by unfold L1081; decide : ¬ L1081 Bool m6) (claim Bool m6 (by unfold L2850; decide))
#print axioms c2850_1081_disprove

theorem c2850_3568_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2850 A op → L3568 A op) := by
  intro claim
  exact (by unfold L3568; decide : ¬ L3568 Bool m6) (claim Bool m6 (by unfold L2850; decide))
#print axioms c2850_3568_disprove

theorem c2850_3611_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2850 A op → L3611 A op) := by
  intro claim
  exact (by unfold L3611; decide : ¬ L3611 Bool m6) (claim Bool m6 (by unfold L2850; decide))
#print axioms c2850_3611_disprove

theorem c2850_680_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2850 A op → L680 A op) := by
  intro claim
  exact (by unfold L680; decide : ¬ L680 Bool m12) (claim Bool m12 (by unfold L2850; decide))
#print axioms c2850_680_disprove

theorem c2850_3878_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2850 A op → L3878 A op) := by
  intro claim
  exact (by unfold L3878; decide : ¬ L3878 Bool m12) (claim Bool m12 (by unfold L2850; decide))
#print axioms c2850_3878_disprove

theorem c2850_1466_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2850 A op → L1466 A op) := by
  intro claim
  exact (by unfold L1466; decide : ¬ L1466 Bool m6) (claim Bool m6 (by unfold L2850; decide))
#print axioms c2850_1466_disprove

theorem c11_3870_prove : (∀ (A : Type) (op : A → A → A), L11 A op → L3870 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (congrArg (fun hole => (op hole x)) (Eq.symm (h x y))))))
#print axioms c11_3870_prove
