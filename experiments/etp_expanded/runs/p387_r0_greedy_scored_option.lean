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

theorem c3792_2475_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3792 A op → L2475 A op) := by
  intro claim
  exact (by unfold L2475; decide : ¬ L2475 Bool m0) (claim Bool m0 (by unfold L3792; decide))
#print axioms c3792_2475_disprove

theorem c3792_174_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3792 A op → L174 A op) := by
  intro claim
  exact (by unfold L174; decide : ¬ L174 Bool m0) (claim Bool m0 (by unfold L3792; decide))
#print axioms c3792_174_disprove

theorem c3792_1478_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3792 A op → L1478 A op) := by
  intro claim
  exact (by unfold L1478; decide : ¬ L1478 Bool m0) (claim Bool m0 (by unfold L3792; decide))
#print axioms c3792_1478_disprove

theorem c3792_2849_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3792 A op → L2849 A op) := by
  intro claim
  exact (by unfold L2849; decide : ¬ L2849 Bool m0) (claim Bool m0 (by unfold L3792; decide))
#print axioms c3792_2849_disprove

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

theorem c44_3417_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3417 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op z (op y x)))
#print axioms c44_3417_prove

theorem c3792_3417_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L3417 A op) := fun A op h => c44_3417_prove A op (c3792_44_prove A op h)
#print axioms c3792_3417_prove

theorem c44_4304_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4304 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op x y) z (op y y))
#print axioms c44_4304_prove

theorem c3792_4304_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L4304 A op) := fun A op h => c44_4304_prove A op (c3792_44_prove A op h)
#print axioms c3792_4304_prove

theorem c44_4437_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4437 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op y x) (op x y) z)
#print axioms c44_4437_prove

theorem c3792_4437_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L4437 A op) := fun A op h => c44_4437_prove A op (c3792_44_prove A op h)
#print axioms c3792_4437_prove

theorem c44_392_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L392 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op y z) z)
#print axioms c44_392_prove

theorem c3792_392_prove : (∀ (A : Type) (op : A → A → A), L3792 A op → L392 A op) := fun A op h => c44_392_prove A op (c3792_44_prove A op h)
#print axioms c3792_392_prove
