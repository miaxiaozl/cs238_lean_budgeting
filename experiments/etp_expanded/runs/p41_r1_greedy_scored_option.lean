import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L389 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) z)
def L394 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) x)
def L633 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op (op x y) y)))
def L917 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y y) (op x y)))
def L1652 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op x z) z))
def L2148 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) (op y x))
def L2468 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y y) x)) z)
def L3154 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) y) y) z)
def L3237 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) z) x)
def L3812 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op z z))
def L4614 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op z x) x)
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

theorem c3812_1652_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3812 A op → L1652 A op) := by
  intro claim
  exact (by unfold L1652; decide : ¬ L1652 Bool m0) (claim Bool m0 (by unfold L3812; decide))
#print axioms c3812_1652_disprove

theorem c3812_2468_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3812 A op → L2468 A op) := by
  intro claim
  exact (by unfold L2468; decide : ¬ L2468 Bool m0) (claim Bool m0 (by unfold L3812; decide))
#print axioms c3812_2468_disprove

theorem c3812_2148_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3812 A op → L2148 A op) := by
  intro claim
  exact (by unfold L2148; decide : ¬ L2148 Bool m0) (claim Bool m0 (by unfold L3812; decide))
#print axioms c3812_2148_disprove

theorem c3812_917_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3812 A op → L917 A op) := by
  intro claim
  exact (by unfold L917; decide : ¬ L917 Bool m0) (claim Bool m0 (by unfold L3812; decide))
#print axioms c3812_917_disprove

theorem c3812_3154_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3812 A op → L3154 A op) := by
  intro claim
  exact (by unfold L3154; decide : ¬ L3154 Bool m0) (claim Bool m0 (by unfold L3812; decide))
#print axioms c3812_3154_disprove

theorem c3812_633_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3812 A op → L633 A op) := by
  intro claim
  exact (by unfold L633; decide : ¬ L633 Bool m0) (claim Bool m0 (by unfold L3812; decide))
#print axioms c3812_633_disprove

theorem c3812_3237_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3812 A op → L3237 A op) := by
  intro claim
  exact (by unfold L3237; decide : ¬ L3237 Bool m0) (claim Bool m0 (by unfold L3812; decide))
#print axioms c3812_3237_disprove

theorem c3812_4614_prove : (∀ (A : Type) (op : A → A → A), L3812 A op → L4614 A op) := by
  intro A op h x y z
  have step0 : (op (op x x) y) = (op (op y y) (op y y)) := h (op x x) y y
  have step1 : (op (op x x) y) = (op (op x y) (op x x)) := h (op x x) y x
  have step2 : (op y y) = (op (op x y) (op x x)) := h y y x
  have step3 : (op (op (op x x) y) (op (op x x) y)) = (op (op y y) (op y y)) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op (op (op x x) y) (op (op x x) y)) = (op (op (op (op z x) x) (op (op x x) y)) (op (op (op z x) x) (op (op z x) x))) := h (op (op x x) y) (op (op x x) y) (op (op z x) x)
  have step5 : (op (op z x) x) = (op (op x x) (op x x)) := h (op z x) x x
  have step6 : (op y x) = (op (op x x) (op x x)) := h y x x
  have step7 : (op (op (op z x) x) (op (op x x) y)) = (op (op y x) (op y y)) := congr (congrArg op (Eq.trans step5 (Eq.symm step6))) (Eq.trans step1 (Eq.symm step2))
  have step8 : (op (op z x) x) = (op (op y x) (op y y)) := h (op z x) x y
  have step9 : (op x x) = (op (op x x) (op x x)) := h x x x
  have step10 : (op (op (op z x) x) (op (op z x) x)) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans step5 (Eq.symm step9))) (Eq.trans step5 (Eq.symm step9))
  have step11 : (op (op (op (op z x) x) (op (op x x) y)) (op (op (op z x) x) (op (op z x) x))) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step7 (Eq.symm step8)) step5) (Eq.symm step9))) (Eq.trans step10 (Eq.symm step9))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) step11) (Eq.symm step5))
#print axioms c3812_4614_prove
