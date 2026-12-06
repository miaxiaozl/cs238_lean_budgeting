import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L377 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) x)
def L913 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y x) (op z y)))
def L1054 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y (op y z)) w))
def L2356 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op z z))) y)
def L2382 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op y x))) y)
def L2747 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op y y)) y)
def L3610 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op y z) w))
def L4290 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op y (op x x))
def L4380 (A : Type) (op : A → A → A) := ∀ x : A, (op x (op x x)) = (op (op x x) x)
def L4435 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op (op x y) x)
def L4655 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op x z) y)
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

theorem c1054_3610_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1054 A op → L3610 A op) := by
  intro claim
  exact (by unfold L3610; decide : ¬ L3610 Bool m12) (claim Bool m12 (by unfold L1054; decide))
#print axioms c1054_3610_disprove

theorem c1054_2747_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1054 A op → L2747 A op) := by
  intro claim
  exact (by unfold L2747; decide : ¬ L2747 Bool m12) (claim Bool m12 (by unfold L1054; decide))
#print axioms c1054_2747_disprove

theorem c1054_2356_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1054 A op → L2356 A op) := by
  intro claim
  exact (by unfold L2356; decide : ¬ L2356 Bool m12) (claim Bool m12 (by unfold L1054; decide))
#print axioms c1054_2356_disprove

theorem c1054_4290_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1054 A op → L4290 A op) := by
  intro claim
  exact (by unfold L4290; decide : ¬ L4290 Bool m12) (claim Bool m12 (by unfold L1054; decide))
#print axioms c1054_4290_disprove

theorem c1054_2382_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1054 A op → L2382 A op) := by
  intro claim
  exact (by unfold L2382; decide : ¬ L2382 Bool m12) (claim Bool m12 (by unfold L1054; decide))
#print axioms c1054_2382_disprove

theorem c1054_913_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1054 A op → L913 A op) := by
  intro claim
  exact (by unfold L913; decide : ¬ L913 Bool m12) (claim Bool m12 (by unfold L1054; decide))
#print axioms c1054_913_disprove

theorem c4_4655_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L4655 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) y))) (Eq.symm (h x y))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (Eq.symm (h x z)))) (Eq.symm (h x y)))))
#print axioms c4_4655_prove

theorem c4_4435_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L4435 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x (op y x)))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c4_4435_prove
