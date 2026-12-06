import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L404 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) z)
def L446 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z (op x x))))
def L671 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op x y) z)))
def L758 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y x) y)))
def L1700 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op y z) w))
def L1712 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z z) w))
def L1987 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z y)) (op w x))
def L2791 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y y)) x)
def L2820 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op z w)) u)
def L3465 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op y y) y))
def L3575 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z z) z))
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

theorem c3575_3465_prove : (∀ (A : Type) (op : A → A → A), L3575 A op → L3465 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3575_3465_prove

theorem c3575_404_prove : (∀ (A : Type) (op : A → A → A), L3575 A op → L404 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op (op x x) x)) := h x y x
  have step1 : (op x x) = (op x (op (op x x) x)) := h x x x
  have step2 : (op (op x x) x) = (op x (op (op x x) x)) := h (op x x) x x
  have step3 : (op y (op x x)) = (op y (op (op x x) x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op y (op x x)) = (op (op x x) (op (op x x) x)) := h y (op x x) x
  have step5 : (op x (op x x)) = (op (op x x) (op (op x x) x)) := h x (op x x) x
  have step6 : (op x (op x x)) = (op x (op (op x x) x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step7 : (op x x) = (op x (op (op y y) y)) := h x x y
  have step8 : (op (op y y) y) = (op y (op (op x x) x)) := h (op y y) y x
  have step9 : (op x (op x y)) = (op x (op (op y y) y)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step8))
  have step10 : (op x (op x y)) = (op (op x y) (op (op x x) x)) := h x (op x y) x
  have step11 : (op (op (op z z) z) (op x y)) = (op (op x y) (op (op x x) x)) := h (op (op z z) z) (op x y) x
  have step12 : (op (op (op z z) z) (op x y)) = (op (op x y) (op (op z z) z)) := h (op (op z z) z) (op x y) z
  have step13 : (op (op x y) (op (op z z) z)) = (op (op (op z z) z) (op (op (op (op z z) z) (op (op z z) z)) (op (op z z) z))) := h (op x y) (op (op z z) z) (op (op z z) z)
  have step14 : (op z (op (op z z) z)) = (op (op (op z z) z) (op (op (op (op z z) z) (op (op z z) z)) (op (op z z) z))) := h z (op (op z z) z) (op (op z z) z)
  have step15 : (op (op z z) z) = (op z (op (op z z) z)) := h (op z z) z z
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step5)) step6) (Eq.symm step1)) step7) (Eq.symm step9)) step10) (Eq.symm step11)) step12) step13) (Eq.symm step14)) (Eq.symm step15))
#print axioms c3575_404_prove

theorem c3575_44_prove : (∀ (A : Type) (op : A → A → A), L3575 A op → L44 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op (op x x) x)) := h x y x
  have step1 : (op x x) = (op x (op (op x x) x)) := h x x x
  have step2 : (op (op x x) x) = (op x (op (op x x) x)) := h (op x x) x x
  have step3 : (op y (op x x)) = (op y (op (op x x) x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op y (op x x)) = (op (op x x) (op (op x x) x)) := h y (op x x) x
  have step5 : (op x (op x x)) = (op (op x x) (op (op x x) x)) := h x (op x x) x
  have step6 : (op x (op x x)) = (op x (op (op x x) x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step7 : (op x x) = (op x (op (op y y) y)) := h x x y
  have step8 : (op (op y y) y) = (op y (op (op x x) x)) := h (op y y) y x
  have step9 : (op x (op x y)) = (op x (op (op y y) y)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step8))
  have step10 : (op x (op x y)) = (op (op x y) (op (op y y) y)) := h x (op x y) y
  have step11 : (op (op x y) (op (op y y) y)) = (op (op x y) (op x y)) := congr (congrArg op rfl) (Eq.trans step8 (Eq.symm step0))
  have step12 : (op (op x y) (op x y)) = (op (op x y) (op (op (op x y) (op x y)) (op x y))) := h (op x y) (op x y) (op x y)
  have step13 : (op z (op x y)) = (op (op x y) (op (op (op x y) (op x y)) (op x y))) := h z (op x y) (op x y)
  have step14 : (op z (op x y)) = (op z (op (op x x) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step5)) step6) (Eq.symm step2))
  have step15 : (op y z) = (op z (op (op x x) x)) := h y z x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step5)) step6) (Eq.symm step1)) step7) (Eq.symm step9)) step10) step11) step12) (Eq.symm step13)) step14) (Eq.symm step15))
#print axioms c3575_44_prove

theorem c3575_2791_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L2791 A op) := by
  intro claim
  exact (by unfold L2791; decide : ¬ L2791 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_2791_disprove

theorem c3575_671_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L671 A op) := by
  intro claim
  exact (by unfold L671; decide : ¬ L671 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_671_disprove

theorem c3575_1712_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L1712 A op) := by
  intro claim
  exact (by unfold L1712; decide : ¬ L1712 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_1712_disprove

theorem c3575_446_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L446 A op) := by
  intro claim
  exact (by unfold L446; decide : ¬ L446 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_446_disprove

theorem c3575_1987_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L1987 A op) := by
  intro claim
  exact (by unfold L1987; decide : ¬ L1987 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_1987_disprove

theorem c3575_1700_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L1700 A op) := by
  intro claim
  exact (by unfold L1700; decide : ¬ L1700 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_1700_disprove

theorem c3575_758_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L758 A op) := by
  intro claim
  exact (by unfold L758; decide : ¬ L758 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_758_disprove

theorem c3575_2820_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3575 A op → L2820 A op) := by
  intro claim
  exact (by unfold L2820; decide : ¬ L2820 Bool m0) (claim Bool m0 (by unfold L3575; decide))
#print axioms c3575_2820_disprove
