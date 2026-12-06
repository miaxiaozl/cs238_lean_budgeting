import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L325 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y x))
def L505 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op x (op y z))))
def L1472 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op z (op z w)))
def L1811 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w y) x))
def L2398 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op z x))) x)
def L3188 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) x) w) x)
def L3221 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) z) z) w)
def L3925 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op y x)) y)
def L3926 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op y x)) z)
def L4105 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y z) y) y)
def L4334 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op z (op w x))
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

theorem c3926_505_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L505 A op) := by
  intro claim
  exact (by unfold L505; decide : ¬ L505 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_505_disprove

theorem c3926_3925_prove : (∀ (A : Type) (op : A → A → A), L3926 A op → L3925 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c3926_3925_prove

theorem c3926_325_prove : (∀ (A : Type) (op : A → A → A), L3926 A op → L325 A op) := by
  intro A op h x y
  have step0 : (op x y) = (op (op x (op y x)) x) := h x y x
  have step1 : (op (op y x) x) = (op (op (op y x) (op x (op y x))) (op x (op y x))) := h (op y x) x (op x (op y x))
  have step2 : (op (op y x) (op x (op y x))) = (op (op (op y x) (op (op x (op y x)) (op y x))) (op x (op y x))) := h (op y x) (op x (op y x)) (op x (op y x))
  have step3 : (op x y) = (op (op x (op y x)) (op x y)) := h x y (op x y)
  have step4 : (op x y) = (op (op x (op y x)) (op x (op y x))) := h x y (op x (op y x))
  have step5 : (op (op x (op y x)) (op (op x (op y x)) (op x (op y x)))) = (op (op x (op y x)) (op x y)) := congr (congrArg op rfl) (Eq.symm step4)
  have step6 : (op (op x y) (op y x)) = (op (op (op x (op y x)) (op (op x (op y x)) (op x (op y x)))) (op y x)) := congr (congrArg op (Eq.trans step3 (Eq.symm step5))) rfl
  have step7 : (op (op x (op y x)) (op x (op y x))) = (op (op (op x (op y x)) (op (op x (op y x)) (op x (op y x)))) (op y x)) := h (op x (op y x)) (op x (op y x)) (op y x)
  have step8 : (op (op y x) (op (op x y) (op y x))) = (op (op y x) (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step6 (Eq.symm step7)) (Eq.symm step4))
  have step9 : (op x y) = (op (op x (op y x)) (op y x)) := h x y (op y x)
  have step10 : (op (op y x) (op (op x (op y x)) (op y x))) = (op (op y x) (op x y)) := congr (congrArg op rfl) (Eq.symm step9)
  have step11 : (op (op (op y x) (op (op x y) (op y x))) (op x (op y x))) = (op (op (op y x) (op (op x (op y x)) (op y x))) (op x (op y x))) := congr (congrArg op (Eq.trans step8 (Eq.symm step10))) rfl
  have step12 : (op (op y x) (op x y)) = (op (op (op y x) (op (op x y) (op y x))) (op x (op y x))) := h (op y x) (op x y) (op x (op y x))
  have step13 : (op (op (op y x) (op x (op y x))) (op x (op y x))) = (op (op (op y x) (op (op x (op y x)) (op y x))) (op x (op y x))) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step2 (Eq.symm step11)) (Eq.symm step12)) (Eq.symm step10))) rfl
  have step14 : (op y x) = (op (op y (op x y)) x) := h y x x
  have step15 : (op (op (op x (op y x)) (op (op x (op y x)) (op x (op y x)))) y) = (op (op x y) y) := congr (congrArg op (Eq.trans step5 (Eq.symm step3))) rfl
  have step16 : (op (op x (op y x)) (op x (op y x))) = (op (op (op x (op y x)) (op (op x (op y x)) (op x (op y x)))) y) := h (op x (op y x)) (op x (op y x)) y
  have step17 : (op y (op (op x y) y)) = (op y (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.symm step15) (Eq.symm step16)) (Eq.symm step4))
  have step18 : (op (op y (op (op x y) y)) x) = (op (op y (op x y)) x) := congr (congrArg op step17) rfl
  have step19 : (op y (op x y)) = (op (op y (op (op x y) y)) x) := h y (op x y) x
  have step20 : (op (op y x) (op x y)) = (op (op y (op x y)) (op x y)) := congr (congrArg op (Eq.trans (Eq.trans step14 (Eq.symm step18)) (Eq.symm step19))) rfl
  have step21 : (op y x) = (op (op y (op x y)) (op x y)) := h y x (op x y)
  have step22 : (op x (op (op y x) x)) = (op x (op y x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 step13) (Eq.symm step11)) (Eq.symm step12)) step20) (Eq.symm step21))
  have step23 : (op (op x (op y x)) x) = (op (op x (op (op y x) x)) x) := congr (congrArg op (Eq.symm step22)) rfl
  have step24 : (op x (op y x)) = (op (op x (op (op y x) x)) x) := h x (op y x) x
  exact (Eq.trans (Eq.trans step0 step23) (Eq.symm step24))
#print axioms c3926_325_prove

theorem c3926_1811_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L1811 A op) := by
  intro claim
  exact (by unfold L1811; decide : ¬ L1811 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_1811_disprove

theorem c3926_3221_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L3221 A op) := by
  intro claim
  exact (by unfold L3221; decide : ¬ L3221 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_3221_disprove

theorem c3926_3188_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L3188 A op) := by
  intro claim
  exact (by unfold L3188; decide : ¬ L3188 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_3188_disprove

theorem c3926_4105_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L4105 A op) := by
  intro claim
  exact (by unfold L4105; decide : ¬ L4105 Bool m12) (claim Bool m12 (by unfold L3926; decide))
#print axioms c3926_4105_disprove

theorem c3926_4334_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L4334 A op) := by
  intro claim
  exact (by unfold L4334; decide : ¬ L4334 Bool m12) (claim Bool m12 (by unfold L3926; decide))
#print axioms c3926_4334_disprove

theorem c3926_2398_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L2398 A op) := by
  intro claim
  exact (by unfold L2398; decide : ¬ L2398 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_2398_disprove

theorem c3926_1472_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3926 A op → L1472 A op) := by
  intro claim
  exact (by unfold L1472; decide : ¬ L1472 Bool m0) (claim Bool m0 (by unfold L3926; decide))
#print axioms c3926_1472_disprove
