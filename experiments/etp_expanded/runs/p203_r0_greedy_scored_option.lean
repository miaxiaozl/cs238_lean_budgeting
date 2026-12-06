import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L95 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w y)))
def L193 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op y w))
def L307 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x x))
def L323 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op x y))
def L339 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z y))
def L1594 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op z x)))
def L2015 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op y y))
def L2957 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) x) y)
def L2978 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) y) y)
def L3046 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y (op z w)) u) z)
def L3755 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y x) (op z y))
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

theorem c3755_2978_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3755 A op → L2978 A op) := by
  intro claim
  exact (by unfold L2978; decide : ¬ L2978 Bool m0) (claim Bool m0 (by unfold L3755; decide))
#print axioms c3755_2978_disprove

theorem c3755_1594_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3755 A op → L1594 A op) := by
  intro claim
  exact (by unfold L1594; decide : ¬ L1594 Bool m0) (claim Bool m0 (by unfold L3755; decide))
#print axioms c3755_1594_disprove

theorem c3755_2957_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3755 A op → L2957 A op) := by
  intro claim
  exact (by unfold L2957; decide : ¬ L2957 Bool m0) (claim Bool m0 (by unfold L3755; decide))
#print axioms c3755_2957_disprove

theorem c3755_95_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3755 A op → L95 A op) := by
  intro claim
  exact (by unfold L95; decide : ¬ L95 Bool m0) (claim Bool m0 (by unfold L3755; decide))
#print axioms c3755_95_disprove

theorem c3755_2015_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3755 A op → L2015 A op) := by
  intro claim
  exact (by unfold L2015; decide : ¬ L2015 Bool m0) (claim Bool m0 (by unfold L3755; decide))
#print axioms c3755_2015_disprove

theorem c3755_193_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3755 A op → L193 A op) := by
  intro claim
  exact (by unfold L193; decide : ¬ L193 Bool m0) (claim Bool m0 (by unfold L3755; decide))
#print axioms c3755_193_disprove

theorem c3755_3046_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3755 A op → L3046 A op) := by
  intro claim
  exact (by unfold L3046; decide : ¬ L3046 Bool m0) (claim Bool m0 (by unfold L3755; decide))
#print axioms c3755_3046_disprove

theorem c3755_307_prove : (∀ (A : Type) (op : A → A → A), L3755 A op → L307 A op) := by
  intro A op h x
  have step0 : (op x x) = (op (op x x) (op x x)) := h x x x
  have step1 : (op (op x x) x) = (op (op x (op x x)) (op x x)) := h (op x x) x x
  have step2 : (op (op x (op x x)) (op x x)) = (op (op (op x x) (op x (op x x))) (op (op x (op x x)) (op x x))) := h (op x (op x x)) (op x x) (op x (op x x))
  have step3 : (op (op (op x x) (op x x)) (op x (op x x))) = (op (op x x) (op x (op x x))) := congr (congrArg op (Eq.symm step0)) rfl
  have step4 : (op (op x x) (op x x)) = (op (op (op x x) (op x x)) (op x (op x x))) := h (op x x) (op x x) x
  have step5 : (op (op (op x x) (op x (op x x))) (op (op x (op x x)) (op x x))) = (op (op x x) (op (op x x) x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.symm step3) (Eq.symm step4)) (Eq.symm step0))) (Eq.symm step1)
  have step6 : (op x x) = (op (op x x) (op (op x x) x)) := h x x (op x x)
  have step7 : (op (op (op x x) x) (op (op x (op x x)) (op x x))) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step1 step2) step5) (Eq.symm step6))) (Eq.trans (Eq.trans step2 step5) (Eq.symm step6))
  have step8 : (op x (op x x)) = (op (op (op x x) x) (op (op x (op x x)) (op x x))) := h x (op x x) (op x (op x x))
  exact (Eq.trans (Eq.trans step0 (Eq.symm step7)) (Eq.symm step8))
#print axioms c3755_307_prove

theorem c339_323_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L323 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v1 (op v3 v1) v2))
  exact (derived6 x y x x)
#print axioms c339_323_prove
