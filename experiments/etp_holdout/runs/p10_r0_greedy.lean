import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L2393 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op y w))) x)
def L2442 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x x) x)) y)
def L2579 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z x) w)) x)
def L3096 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x y) z) z) w)
def L3554 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op y (op (op x z) w))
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

theorem c3096_2393_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3096 A op → L2393 A op) := by
  intro claim
  exact (by unfold L2393; decide : ¬ L2393 Bool m3) (claim Bool m3 (by unfold L3096; decide))
#print axioms c3096_2393_disprove

theorem c2579_3554_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2579 A op → L3554 A op) := by
  intro claim
  exact (by unfold L3554; decide : ¬ L3554 Bool m10) (claim Bool m10 (by unfold L2579; decide))
#print axioms c2579_3554_disprove

theorem c3096_3554_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3096 A op → L3554 A op) := by
  intro claim
  exact (by unfold L3554; decide : ¬ L3554 Bool m3) (claim Bool m3 (by unfold L3096; decide))
#print axioms c3096_3554_disprove

theorem c2579_2442_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2579 A op → L2442 A op) := by
  intro claim
  exact (by unfold L2442; decide : ¬ L2442 Bool m10) (claim Bool m10 (by unfold L2579; decide))
#print axioms c2579_2442_disprove

theorem c2_2393_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2393 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w)) (Eq.symm (Eq.trans rfl (h (op (op y (op z (op y w))) x) w))))
#print axioms c2_2393_prove

theorem c2_3554_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3554 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h (op x y) w)) (Eq.symm (Eq.trans rfl (h (op y (op (op x z) w)) w))))
#print axioms c2_3554_prove

theorem c5_2393_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2393 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (Eq.symm (h x (op y (op z (op y w))))))))
#print axioms c5_2393_prove

theorem c2_2442_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2442 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op (op x (op (op x x) x)) y) x))))
#print axioms c2_2442_prove
