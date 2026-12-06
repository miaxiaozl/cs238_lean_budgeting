import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L209 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) y)
def L212 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) y)
def L251 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) y)
def L1287 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x y) x) z))
def L2467 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y y) x)) y)
def L2558 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) z)) x)
def L3033 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z w)) y) u)
def L3222 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) z) w) x)
def L3861 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, (op x y) = (op (op z w) (op u v))
def L4400 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op x y) z)
def L4597 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op x x) z)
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

theorem c2467_3222_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2467 A op → L3222 A op) := by
  intro claim
  exact (by unfold L3222; decide : ¬ L3222 Bool m3) (claim Bool m3 (by unfold L2467; decide))
#print axioms c2467_3222_disprove

theorem c2467_1287_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2467 A op → L1287 A op) := by
  intro claim
  exact (by unfold L1287; decide : ¬ L1287 Bool m3) (claim Bool m3 (by unfold L2467; decide))
#print axioms c2467_1287_disprove

theorem c2467_4400_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2467 A op → L4400 A op) := by
  intro claim
  exact (by unfold L4400; decide : ¬ L4400 Bool m3) (claim Bool m3 (by unfold L2467; decide))
#print axioms c2467_4400_disprove

theorem c2467_2558_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2467 A op → L2558 A op) := by
  intro claim
  exact (by unfold L2558; decide : ¬ L2558 Bool m3) (claim Bool m3 (by unfold L2467; decide))
#print axioms c2467_2558_disprove

theorem c2467_3033_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2467 A op → L3033 A op) := by
  intro claim
  exact (by unfold L3033; decide : ¬ L3033 Bool m3) (claim Bool m3 (by unfold L2467; decide))
#print axioms c2467_3033_disprove

theorem c2467_251_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2467 A op → L251 A op) := by
  intro claim
  exact (by unfold L251; decide : ¬ L251 Bool m3) (claim Bool m3 (by unfold L2467; decide))
#print axioms c2467_251_disprove

theorem c2467_3861_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2467 A op → L3861 A op) := by
  intro claim
  exact (by unfold L3861; decide : ¬ L3861 Bool m3) (claim Bool m3 (by unfold L2467; decide))
#print axioms c2467_3861_disprove

theorem c24_4597_prove : (∀ (A : Type) (op : A → A → A), L24 A op → L4597 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h x z)))))
#print axioms c24_4597_prove
