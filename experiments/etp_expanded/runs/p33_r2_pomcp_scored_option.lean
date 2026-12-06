import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L10 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y x))
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L985 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) (op z x)))
def L1108 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op x (op z w)) u))
def L1120 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op y x)) y))
def L1159 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op x w)) y))
def L1251 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op y y) y) x))
def L1475 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op z (op w z)))
def L1999 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z z)) (op y w))
def L2723 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op z y)) w)
def L2866 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op y x)) y) y)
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

theorem c2866_1159_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2866 A op → L1159 A op) := by
  intro claim
  exact (by unfold L1159; decide : ¬ L1159 Bool m12) (claim Bool m12 (by unfold L2866; decide))
#print axioms c2866_1159_disprove

theorem c2866_1120_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2866 A op → L1120 A op) := by
  intro claim
  exact (by unfold L1120; decide : ¬ L1120 Bool m12) (claim Bool m12 (by unfold L2866; decide))
#print axioms c2866_1120_disprove

theorem c2866_1999_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2866 A op → L1999 A op) := by
  intro claim
  exact (by unfold L1999; decide : ¬ L1999 Bool m12) (claim Bool m12 (by unfold L2866; decide))
#print axioms c2866_1999_disprove

theorem c2866_2723_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2866 A op → L2723 A op) := by
  intro claim
  exact (by unfold L2723; decide : ¬ L2723 Bool m12) (claim Bool m12 (by unfold L2866; decide))
#print axioms c2866_2723_disprove

theorem c4_1475_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1475 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op z (op w z))))) (Eq.symm (h x y)))))
#print axioms c4_1475_prove

theorem c2866_1108_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2866 A op → L1108 A op) := by
  intro claim
  exact (by unfold L1108; decide : ¬ L1108 Bool m12) (claim Bool m12 (by unfold L2866; decide))
#print axioms c2866_1108_disprove

theorem c2866_985_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2866 A op → L985 A op) := by
  intro claim
  exact (by unfold L985; decide : ¬ L985 Bool m12) (claim Bool m12 (by unfold L2866; decide))
#print axioms c2866_985_disprove

theorem c4_1251_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1251 A op) := by
  intro A op h x y
  exact (h x (op (op (op y y) y) x))
#print axioms c4_1251_prove

theorem c10_1251_prove : (∀ (A : Type) (op : A → A → A), L10 A op → L1251 A op) := by
  intro A op h x y
  exact (h x (op (op y y) y))
#print axioms c10_1251_prove

theorem c27_1475_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1475 A op) := by
  intro A op h w x y z
  exact (h x y (op z (op w z)))
#print axioms c27_1475_prove
