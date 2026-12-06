import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L80 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z z)))
def L337 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y z))
def L356 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w z))
def L358 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w u))
def L926 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) (op x x)))
def L1675 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op z z) w))
def L1914 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) (op z z))
def L2270 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op y z))) y)
def L2319 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x (op z z))) y)
def L2490 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y z) w)) z)
def L4299 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op z (op x x))
def L4338 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y x)) = (op z (op w u))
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

theorem c4338_80_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4338 A op → L80 A op) := by
  intro claim
  exact (by unfold L80; decide : ¬ L80 Bool m0) (claim Bool m0 (by unfold L4338; decide))
#print axioms c4338_80_disprove

theorem c337_4299_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L4299 A op) := by
  intro A op h x y z
  have step0 : (op x x) = (op x (op x y)) := h x x y
  have step1 : (op x x) = (op x (op x x)) := h x x x
  have step2 : (op x (op x x)) = (op (op x x) (op (op x x) x)) := h x (op x x) x
  have step3 : (op z (op x x)) = (op (op x x) (op (op x x) x)) := h z (op x x) x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) step2) (Eq.symm step3))
#print axioms c337_4299_prove

theorem c4338_1675_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4338 A op → L1675 A op) := by
  intro claim
  exact (by unfold L1675; decide : ¬ L1675 Bool m0) (claim Bool m0 (by unfold L4338; decide))
#print axioms c4338_1675_disprove

theorem c4338_926_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4338 A op → L926 A op) := by
  intro claim
  exact (by unfold L926; decide : ¬ L926 Bool m0) (claim Bool m0 (by unfold L4338; decide))
#print axioms c4338_926_disprove

theorem c4338_4299_prove : (∀ (A : Type) (op : A → A → A), L4338 A op → L4299 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 v5 : A, (op v0 (op v1 v2)) = (op v3 (op v4 v5)) := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (h v2 v1 v0 v0 v0)) (h v5 v4 v0 v0 v3))
  exact (derived2 x x y z x x)
#print axioms c4338_4299_prove

theorem c4338_2270_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4338 A op → L2270 A op) := by
  intro claim
  exact (by unfold L2270; decide : ¬ L2270 Bool m0) (claim Bool m0 (by unfold L4338; decide))
#print axioms c4338_2270_disprove

theorem c4338_2319_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4338 A op → L2319 A op) := by
  intro claim
  exact (by unfold L2319; decide : ¬ L2319 Bool m0) (claim Bool m0 (by unfold L4338; decide))
#print axioms c4338_2319_disprove

theorem c4338_1914_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4338 A op → L1914 A op) := by
  intro claim
  exact (by unfold L1914; decide : ¬ L1914 Bool m0) (claim Bool m0 (by unfold L4338; decide))
#print axioms c4338_1914_disprove

theorem c4338_2490_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4338 A op → L2490 A op) := by
  intro claim
  exact (by unfold L2490; decide : ¬ L2490 Bool m0) (claim Bool m0 (by unfold L4338; decide))
#print axioms c4338_2490_disprove
