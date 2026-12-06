import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L9 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x y))
def L105 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) y))
def L1032 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x (op y z)) y))
def L1260 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y z) x) z))
def L1312 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op y x) x) x))
def L1736 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op (op y z) z))
def L2118 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) z) (op z w))
def L2295 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op x y))) z)
def L3425 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z (op w x)))
def L3869 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x (op y x)) z)
def L4411 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op y z) x)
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

theorem c1032_2118_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1032 A op → L2118 A op) := by
  intro claim
  exact (by unfold L2118; decide : ¬ L2118 Bool m12) (claim Bool m12 (by unfold L1032; decide))
#print axioms c1032_2118_disprove

theorem c1032_3425_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1032 A op → L3425 A op) := by
  intro claim
  exact (by unfold L3425; decide : ¬ L3425 Bool m12) (claim Bool m12 (by unfold L1032; decide))
#print axioms c1032_3425_disprove

theorem c1032_1736_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1032 A op → L1736 A op) := by
  intro claim
  exact (by unfold L1736; decide : ¬ L1736 Bool m12) (claim Bool m12 (by unfold L1032; decide))
#print axioms c1032_1736_disprove

theorem c1032_2295_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1032 A op → L2295 A op) := by
  intro claim
  exact (by unfold L2295; decide : ¬ L2295 Bool m12) (claim Bool m12 (by unfold L1032; decide))
#print axioms c1032_2295_disprove

theorem c1032_4411_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1032 A op → L4411 A op) := by
  intro claim
  exact (by unfold L4411; decide : ¬ L4411 Bool m12) (claim Bool m12 (by unfold L1032; decide))
#print axioms c1032_4411_disprove

theorem c1032_1312_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1032 A op → L1312 A op) := by
  intro claim
  exact (by unfold L1312; decide : ¬ L1312 Bool m12) (claim Bool m12 (by unfold L1032; decide))
#print axioms c1032_1312_disprove

theorem c4_3869_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3869 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (Eq.symm (h x (op y x))))) (Eq.symm (h x z)))))
#print axioms c4_3869_prove

theorem c4_1260_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1260 A op) := by
  intro A op h x y z
  exact (h x (op (op (op y z) x) z))
#print axioms c4_1260_prove
