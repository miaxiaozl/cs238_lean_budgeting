import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L178 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op x z))
def L493 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op z z))))
def L642 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op (op y y) x)))
def L2177 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) x) (op w u))
def L2718 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op z x)) z)
def L2831 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w z)) x)
def L3051 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) x) x) y)
def L3065 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x y) x) x) x)
def L3067 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) x) x) z)
def L3215 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) z) y) y)
def L3824 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) (op y y))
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

theorem c3067_3065_prove : (∀ (A : Type) (op : A → A → A), L3067 A op → L3065 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3067_3065_prove

theorem c3067_3051_prove : (∀ (A : Type) (op : A → A → A), L3067 A op → L3051 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3067_3051_prove

theorem c3067_642_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3067 A op → L642 A op) := by
  intro claim
  exact (by unfold L642; decide : ¬ L642 Bool m3) (claim Bool m3 (by unfold L3067; decide))
#print axioms c3067_642_disprove

theorem c3067_2831_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3067 A op → L2831 A op) := by
  intro claim
  exact (by unfold L2831; decide : ¬ L2831 Bool m3) (claim Bool m3 (by unfold L3067; decide))
#print axioms c3067_2831_disprove

theorem c3067_2718_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3067 A op → L2718 A op) := by
  intro claim
  exact (by unfold L2718; decide : ¬ L2718 Bool m3) (claim Bool m3 (by unfold L3067; decide))
#print axioms c3067_2718_disprove

theorem c3067_3215_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3067 A op → L3215 A op) := by
  intro claim
  exact (by unfold L3215; decide : ¬ L3215 Bool m3) (claim Bool m3 (by unfold L3067; decide))
#print axioms c3067_3215_disprove

theorem c3067_493_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3067 A op → L493 A op) := by
  intro claim
  exact (by unfold L493; decide : ¬ L493 Bool m3) (claim Bool m3 (by unfold L3067; decide))
#print axioms c3067_493_disprove

theorem c3067_3824_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3067 A op → L3824 A op) := by
  intro claim
  exact (by unfold L3824; decide : ¬ L3824 Bool m3) (claim Bool m3 (by unfold L3067; decide))
#print axioms c3067_3824_disprove

theorem c3067_2177_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3067 A op → L2177 A op) := by
  intro claim
  exact (by unfold L2177; decide : ¬ L2177 Bool m3) (claim Bool m3 (by unfold L3067; decide))
#print axioms c3067_2177_disprove

theorem c3067_178_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3067 A op → L178 A op) := by
  intro claim
  exact (by unfold L178; decide : ¬ L178 Bool m3) (claim Bool m3 (by unfold L3067; decide))
#print axioms c3067_178_disprove
