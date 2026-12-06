import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L174 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z z))
def L344 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x z))
def L392 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) z)
def L1478 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op x (op x x)))
def L2475 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y y) z)) w)
def L2849 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op x x)) y) x)
def L3417 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op y x)))
def L3792 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z x) (op y w))
def L4304 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op z (op y y))
def L4437 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op x y) z)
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

theorem c41_4437_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4437 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y x) (op x y) z)
#print axioms c41_4437_prove

theorem c3792_344_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L344 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op y x) (op y x)) := h x x y y
  have step1 : (op y x) = (op (op x y) (op x y)) := h y y x x
  have step2 : (op (op (op x y) (op x y)) (op (op x y) (op x y))) = (op (op y x) (op y x)) := congr (congrArg op (Eq.symm step1)) (Eq.symm step1)
  have step3 : (op (op x y) (op x y)) = (op (op (op x y) (op x y)) (op (op x y) (op x y))) := h (op x y) (op x y) (op x y) (op x y)
  have step4 : (op y x) = (op (op x y) (op x z)) := h z y x x
  have step5 : (op (op x y) (op x z)) = (op (op (op x y) (op x y)) (op (op x z) (op z (op x z)))) := h (op z (op x z)) (op x y) (op x z) (op x y)
  have step6 : (op (op x y) (op z (op x z))) = (op (op (op x y) (op x y)) (op (op z (op x z)) (op z (op x z)))) := h (op z (op x z)) (op x y) (op z (op x z)) (op x y)
  have step7 : (op (op (op x y) (op x z)) (op (op z (op x z)) (op z (op x z)))) = (op (op (op x y) (op x y)) (op (op z (op x z)) (op z (op x z)))) := congr (congrArg op (Eq.trans (Eq.symm step4) step1)) rfl
  have step8 : (op (op x z) (op z (op x z))) = (op (op (op x y) (op x z)) (op (op z (op x z)) (op z (op x z)))) := h (op z (op x z)) (op x z) (op z (op x z)) (op x y)
  have step9 : (op (op (op x y) (op x z)) (op (op x y) (op z (op x z)))) = (op (op (op x y) (op x y)) (op (op x z) (op z (op x z)))) := congr (congrArg op (Eq.trans (Eq.symm step4) step1)) (Eq.trans (Eq.trans step6 (Eq.symm step7)) (Eq.symm step8))
  have step10 : (op (op x z) (op x y)) = (op (op (op x y) (op x z)) (op (op x y) (op z (op x z)))) := h (op z (op x z)) (op x z) (op x y) (op x y)
  have step11 : (op z x) = (op (op x z) (op x y)) := h y z x x
  have step12 : (op z x) = (op (op (op z (op x z)) z) (op x (op z (op x z)))) := h (op z (op x z)) z x (op z (op x z))
  have step13 : (op x (op z (op x z))) = (op (op y x) (op (op z (op x z)) (op z (op x z)))) := h (op z (op x z)) x (op z (op x z)) y
  have step14 : (op (op y x) (op (op z (op x z)) (op z (op x z)))) = (op (op (op x y) (op x y)) (op (op z (op x z)) (op z (op x z)))) := congr (congrArg op step1) rfl
  have step15 : (op (op (op z (op x z)) z) (op x (op z (op x z)))) = (op (op (op z (op x z)) z) (op (op x y) (op z (op x z)))) := congr (congrArg op rfl) (Eq.trans (Eq.trans step13 step14) (Eq.symm step6))
  have step16 : (op (op (op z (op x z)) z) (op (op x z) (op z (op x z)))) = (op (op (op z (op x z)) z) (op (op x y) (op z (op x z)))) := congr (congrArg op rfl) (Eq.trans (Eq.trans step8 step7) (Eq.symm step6))
  have step17 : (op z (op x z)) = (op (op (op z (op x z)) z) (op (op x z) (op z (op x z)))) := h (op z (op x z)) z (op x z) (op z (op x z))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step2)) (Eq.symm step3)) (Eq.symm step1)) step4) step5) (Eq.symm step9)) (Eq.symm step10)) (Eq.symm step11)) step12) step15) (Eq.symm step16)) (Eq.symm step17))
#print axioms c3792_344_prove

theorem c344_3417_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L3417 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 v2) v3))
  exact (derived6 x y z (op z (op y x)))
#print axioms c344_3417_prove

theorem c3792_3417_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L3417 A op) := fun A op h => c344_3417_prove A op (c3792_344_prove A op h)
#print axioms c3792_3417_prove

theorem c344_4304_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L4304 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 v2) v3))
  exact (derived6 x (op x y) z (op y y))
#print axioms c344_4304_prove

theorem c3792_4304_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L4304 A op) := fun A op h => c344_4304_prove A op (c3792_344_prove A op h)
#print axioms c3792_4304_prove

theorem c344_4437_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L4437 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v2)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (h v3 (op v0 v3) v2))
  exact (Eq.symm (derived2 (op x y) z x y))
#print axioms c344_4437_prove

theorem c3792_4437_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L4437 A op) := fun A op h => c344_4437_prove A op (c3792_344_prove A op h)
#print axioms c3792_4437_prove

theorem c344_392_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L392 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 v2) v3))
  exact (derived6 x y (op y z) z)
#print axioms c344_392_prove

theorem c3792_392_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L392 A op) := fun A op h => c344_392_prove A op (c3792_344_prove A op h)
#print axioms c3792_392_prove

theorem c3792_44_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L44 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op y x) (op y y)) := h y x y y
  have step1 : (op x y) = (op (op y x) (op y x)) := h x x y y
  have step2 : (op y x) = (op (op x y) (op x y)) := h y y x x
  have step3 : (op (op (op x y) (op x y)) (op (op x y) (op x y))) = (op (op y x) (op y x)) := congr (congrArg op (Eq.symm step2)) (Eq.symm step2)
  have step4 : (op (op x y) (op x y)) = (op (op (op x y) (op x y)) (op (op x y) (op x y))) := h (op x y) (op x y) (op x y) (op x y)
  have step5 : (op z x) = (op (op y z) (op x y)) := h y z x y
  have step6 : (op (op y z) (op x y)) = (op (op (op x y) (op y z)) (op (op x y) (op x y))) := h (op x y) (op y z) (op x y) (op x y)
  have step7 : (op y y) = (op (op x y) (op y z)) := h z y y x
  have step8 : (op (op (op x y) (op y z)) (op (op x y) (op x y))) = (op (op y y) (op y x)) := congr (congrArg op (Eq.symm step7)) (Eq.symm step2)
  have step9 : (op y y) = (op (op y y) (op y x)) := h x y y y
  have step10 : (op (op x y) (op z x)) = (op (op y x) (op y y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step1 (Eq.symm step3)) (Eq.symm step4)) (Eq.symm step2))) (Eq.trans (Eq.trans (Eq.trans step5 step6) step8) (Eq.symm step9))
  have step11 : (op y z) = (op (op x y) (op z x)) := h x y z x
  exact (Eq.trans (Eq.trans step0 (Eq.symm step10)) (Eq.symm step11))
#print axioms c3792_44_prove

theorem c3792_1478_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3792 A op → L1478 A op) := by
  intro claim
  exact (by unfold L1478; decide : ¬ L1478 Bool m0) (claim Bool m0 (by unfold L3792; decide))
#print axioms c3792_1478_disprove

theorem c41_3417_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3417 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op z (op y x)))
#print axioms c41_3417_prove

theorem c3792_2475_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3792 A op → L2475 A op) := by
  intro claim
  exact (by unfold L2475; decide : ¬ L2475 Bool m0) (claim Bool m0 (by unfold L3792; decide))
#print axioms c3792_2475_disprove

theorem c3792_2849_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3792 A op → L2849 A op) := by
  intro claim
  exact (by unfold L2849; decide : ¬ L2849 Bool m0) (claim Bool m0 (by unfold L3792; decide))
#print axioms c3792_2849_disprove

theorem c3792_174_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3792 A op → L174 A op) := by
  intro claim
  exact (by unfold L174; decide : ¬ L174 Bool m0) (claim Bool m0 (by unfold L3792; decide))
#print axioms c3792_174_disprove
