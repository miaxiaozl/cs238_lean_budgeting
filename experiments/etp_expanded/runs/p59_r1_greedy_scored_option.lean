import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L228 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y x)) x)
def L235 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) y)
def L273 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) y) x)
def L462 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op x (op y (op z (op w u))))
def L666 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op (op x x) x)))
def L1118 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y (op x z)) w))
def L1161 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op x w)) w))
def L1645 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op (op x x) y))
def L2533 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op y x) y)) x)
def L3921 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op x z)) y)
def L4090 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op y y) x) x)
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

theorem c666_1118_disprove : ¬ (∀ (A : Type) (op : A → A → A), L666 A op → L1118 A op) := by
  intro claim
  exact (by unfold L1118; decide : ¬ L1118 Bool m10) (claim Bool m10 (by unfold L666; decide))
#print axioms c666_1118_disprove

theorem c666_462_disprove : ¬ (∀ (A : Type) (op : A → A → A), L666 A op → L462 A op) := by
  intro claim
  exact (by unfold L462; decide : ¬ L462 Bool m10) (claim Bool m10 (by unfold L666; decide))
#print axioms c666_462_disprove

theorem c666_235_disprove : ¬ (∀ (A : Type) (op : A → A → A), L666 A op → L235 A op) := by
  intro claim
  exact (by unfold L235; decide : ¬ L235 Bool m10) (claim Bool m10 (by unfold L666; decide))
#print axioms c666_235_disprove

theorem c666_1645_disprove : ¬ (∀ (A : Type) (op : A → A → A), L666 A op → L1645 A op) := by
  intro claim
  exact (by unfold L1645; decide : ¬ L1645 Bool m10) (claim Bool m10 (by unfold L666; decide))
#print axioms c666_1645_disprove

theorem c666_1161_disprove : ¬ (∀ (A : Type) (op : A → A → A), L666 A op → L1161 A op) := by
  intro claim
  exact (by unfold L1161; decide : ¬ L1161 Bool m10) (claim Bool m10 (by unfold L666; decide))
#print axioms c666_1161_disprove

theorem c5_2533_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2533 A op) := by
  intro A op h x y
  exact (h x (op y (op (op y x) y)))
#print axioms c5_2533_prove

theorem c5_3921_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3921 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op x (op x z)))))))
#print axioms c5_3921_prove

theorem c5_4090_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4090 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op (op y y) x))))))
#print axioms c5_4090_prove
