import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L14 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x y))
def L479 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op y (op z x))))
def L500 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op x (op x x))))
def L511 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op y (op x y))))
def L522 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op x z))))
def L634 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op x y) z)))
def L1114 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op x y)) z))
def L1330 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y y) z) z))
def L1505 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z (op y w)))
def L2207 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) z) (op w x))
def L3672 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op x y) (op z z))
def L4377 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op w (op z u))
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

theorem c522_511_prove : (∀ (A : Type) (op : A → A → A), L522 A op → L511 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c522_511_prove

theorem c522_1505_disprove : ¬ (∀ (A : Type) (op : A → A → A), L522 A op → L1505 A op) := by
  intro claim
  exact (by unfold L1505; decide : ¬ L1505 Bool m6) (claim Bool m6 (by unfold L522; decide))
#print axioms c522_1505_disprove

theorem c522_500_prove : (∀ (A : Type) (op : A → A → A), L522 A op → L500 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c522_500_prove

theorem c522_2207_disprove : ¬ (∀ (A : Type) (op : A → A → A), L522 A op → L2207 A op) := by
  intro claim
  exact (by unfold L2207; decide : ¬ L2207 Bool m6) (claim Bool m6 (by unfold L522; decide))
#print axioms c522_2207_disprove

theorem c522_1114_disprove : ¬ (∀ (A : Type) (op : A → A → A), L522 A op → L1114 A op) := by
  intro claim
  exact (by unfold L1114; decide : ¬ L1114 Bool m6) (claim Bool m6 (by unfold L522; decide))
#print axioms c522_1114_disprove

theorem c522_14_prove : (∀ (A : Type) (op : A → A → A), L522 A op → L14 A op) := by
  intro A op h x y
  have step0 : x = (op y (op y (op x (op x x)))) := h x y x
  have step1 : x = (op (op y (op x y)) (op (op y (op x y)) (op y (op x y)))) := h x (op y (op x y)) y
  have step2 : (op x (op (op y (op x y)) (op (op y (op x y)) (op y (op x y))))) = (op x x) := congr (congrArg op rfl) (Eq.symm step1)
  have step3 : (op x (op x (op (op y (op x y)) (op (op y (op x y)) (op y (op x y)))))) = (op x (op x x)) := congr (congrArg op rfl) step2
  have step4 : (op y (op x y)) = (op x (op x (op (op y (op x y)) (op (op y (op x y)) (op y (op x y)))))) := h (op y (op x y)) x (op y (op x y))
  have step5 : y = (op (op y (op x y)) (op (op y (op x y)) (op (op x y) (op y (op x y))))) := h y (op y (op x y)) (op x y)
  have step6 : (op (op y (op x y)) (op (op y (op x y)) (op (op y (op x y)) (op (op x y) (op y (op x y)))))) = (op (op y (op x y)) y) := congr (congrArg op rfl) (Eq.symm step5)
  have step7 : (op x y) = (op (op y (op x y)) (op (op y (op x y)) (op (op y (op x y)) (op (op x y) (op y (op x y)))))) := h (op x y) (op y (op x y)) (op y (op x y))
  have step8 : (op y (op (op y (op x y)) y)) = (op y (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.symm step6) (Eq.symm step7))
  have step9 : (op y (op x (op x x))) = (op y (op y (op (op y (op x y)) y))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.symm step3) (Eq.symm step4)) (Eq.symm step8))
  have step10 : x = (op (op x y) (op (op x y) (op y (op x y)))) := h x (op x y) y
  have step11 : (op (op x y) (op (op x y) (op (op x y) (op y (op x y))))) = (op (op x y) x) := congr (congrArg op rfl) (Eq.symm step10)
  have step12 : y = (op (op x y) (op (op x y) (op (op x y) (op y (op x y))))) := h y (op x y) (op x y)
  have step13 : (op x (op (op x y) x)) = (op x y) := congr (congrArg op rfl) (Eq.trans (Eq.symm step11) (Eq.symm step12))
  have step14 : (op y (op x (op (op x y) x))) = (op y (op x y)) := congr (congrArg op rfl) step13
  have step15 : (op y (op y (op x (op (op x y) x)))) = (op y (op y (op (op y (op x y)) y))) := congr (congrArg op rfl) (Eq.trans step14 (Eq.symm step8))
  have step16 : (op x y) = (op y (op y (op x (op (op x y) x)))) := h (op x y) y x
  have step17 : (op y (op y (op x (op x x)))) = (op y (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step9 (Eq.symm step15)) (Eq.symm step16))
  exact (Eq.trans step0 step17)
#print axioms c522_14_prove

theorem c522_479_disprove : ¬ (∀ (A : Type) (op : A → A → A), L522 A op → L479 A op) := by
  intro claim
  exact (by unfold L479; decide : ¬ L479 Bool m6) (claim Bool m6 (by unfold L522; decide))
#print axioms c522_479_disprove

theorem c522_3672_disprove : ¬ (∀ (A : Type) (op : A → A → A), L522 A op → L3672 A op) := by
  intro claim
  exact (by unfold L3672; decide : ¬ L3672 Bool m6) (claim Bool m6 (by unfold L522; decide))
#print axioms c522_3672_disprove

theorem c522_634_disprove : ¬ (∀ (A : Type) (op : A → A → A), L522 A op → L634 A op) := by
  intro claim
  exact (by unfold L634; decide : ¬ L634 Bool m6) (claim Bool m6 (by unfold L522; decide))
#print axioms c522_634_disprove

theorem c522_4377_disprove : ¬ (∀ (A : Type) (op : A → A → A), L522 A op → L4377 A op) := by
  intro claim
  exact (by unfold L4377; decide : ¬ L4377 Bool m6) (claim Bool m6 (by unfold L522; decide))
#print axioms c522_4377_disprove

theorem c522_1330_disprove : ¬ (∀ (A : Type) (op : A → A → A), L522 A op → L1330 A op) := by
  intro claim
  exact (by unfold L1330; decide : ¬ L1330 Bool m6) (claim Bool m6 (by unfold L522; decide))
#print axioms c522_1330_disprove
