import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L26 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L81 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op z w)))
def L157 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op x y))
def L313 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op x y))
def L609 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op u y))))
def L2786 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op x w)) u)
def L2924 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x z)) y) y)
def L3441 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op z y)))
def L4555 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op z w) w)
def L4679 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) z) = (op (op y z) x)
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

theorem c157_25_prove : (∀ (A : Type) (op : A → A → A), L157 A op → L25 A op) := by
  intro A op h x y
  have step0 : x = (op (op x y) (op x y)) := h x y
  have step1 : (op x y) = (op (op (op x y) x) (op (op x y) x)) := h (op x y) x
  have step2 : (op (op (op (op x y) x) (op (op x y) x)) (op (op (op x y) x) (op (op x y) x))) = (op (op x y) (op x y)) := congr (congrArg op (Eq.symm step1)) (Eq.symm step1)
  have step3 : (op (op x y) x) = (op (op (op (op x y) x) (op (op x y) x)) (op (op (op x y) x) (op (op x y) x))) := h (op (op x y) x) (op (op x y) x)
  exact (Eq.trans (Eq.trans step0 (Eq.symm step2)) (Eq.symm step3))
#print axioms c157_25_prove

theorem c157_26_prove : (∀ (A : Type) (op : A → A → A), L157 A op → L26 A op) := by
  intro A op h x y
  have step0 : x = (op (op x y) (op x y)) := h x y
  have step1 : (op x y) = (op (op (op x y) y) (op (op x y) y)) := h (op x y) y
  have step2 : (op (op (op (op x y) y) (op (op x y) y)) (op (op (op x y) y) (op (op x y) y))) = (op (op x y) (op x y)) := congr (congrArg op (Eq.symm step1)) (Eq.symm step1)
  have step3 : (op (op x y) y) = (op (op (op (op x y) y) (op (op x y) y)) (op (op (op x y) y) (op (op x y) y))) := h (op (op x y) y) (op (op x y) y)
  exact (Eq.trans (Eq.trans step0 (Eq.symm step2)) (Eq.symm step3))
#print axioms c157_26_prove

theorem c157_27_prove : (∀ (A : Type) (op : A → A → A), L157 A op → L27 A op) := by
  intro A op h x y z
  have step0 : x = (op (op x y) (op x y)) := h x y
  have step1 : (op x y) = (op (op (op x y) z) (op (op x y) z)) := h (op x y) z
  have step2 : (op (op (op (op x y) z) (op (op x y) z)) (op (op (op x y) z) (op (op x y) z))) = (op (op x y) (op x y)) := congr (congrArg op (Eq.symm step1)) (Eq.symm step1)
  have step3 : (op (op x y) z) = (op (op (op (op x y) z) (op (op x y) z)) (op (op (op x y) z) (op (op x y) z))) := h (op (op x y) z) (op (op x y) z)
  exact (Eq.trans (Eq.trans step0 (Eq.symm step2)) (Eq.symm step3))
#print axioms c157_27_prove

theorem c157_4555_disprove : ¬ (∀ (A : Type) (op : A → A → A), L157 A op → L4555 A op) := by
  intro claim
  exact (by unfold L4555; decide : ¬ L4555 Bool m3) (claim Bool m3 (by unfold L157; decide))
#print axioms c157_4555_disprove

theorem c157_2924_disprove : ¬ (∀ (A : Type) (op : A → A → A), L157 A op → L2924 A op) := by
  intro claim
  exact (by unfold L2924; decide : ¬ L2924 Bool m3) (claim Bool m3 (by unfold L157; decide))
#print axioms c157_2924_disprove

theorem c157_313_disprove : ¬ (∀ (A : Type) (op : A → A → A), L157 A op → L313 A op) := by
  intro claim
  exact (by unfold L313; decide : ¬ L313 Bool m3) (claim Bool m3 (by unfold L157; decide))
#print axioms c157_313_disprove

theorem c157_81_disprove : ¬ (∀ (A : Type) (op : A → A → A), L157 A op → L81 A op) := by
  intro claim
  exact (by unfold L81; decide : ¬ L81 Bool m3) (claim Bool m3 (by unfold L157; decide))
#print axioms c157_81_disprove

theorem c157_609_disprove : ¬ (∀ (A : Type) (op : A → A → A), L157 A op → L609 A op) := by
  intro claim
  exact (by unfold L609; decide : ¬ L609 Bool m3) (claim Bool m3 (by unfold L157; decide))
#print axioms c157_609_disprove

theorem c157_3441_disprove : ¬ (∀ (A : Type) (op : A → A → A), L157 A op → L3441 A op) := by
  intro claim
  exact (by unfold L3441; decide : ¬ L3441 Bool m3) (claim Bool m3 (by unfold L157; decide))
#print axioms c157_3441_disprove

theorem c157_2786_disprove : ¬ (∀ (A : Type) (op : A → A → A), L157 A op → L2786 A op) := by
  intro claim
  exact (by unfold L2786; decide : ¬ L2786 Bool m3) (claim Bool m3 (by unfold L157; decide))
#print axioms c157_2786_disprove

theorem c157_4679_disprove : ¬ (∀ (A : Type) (op : A → A → A), L157 A op → L4679 A op) := by
  intro claim
  exact (by unfold L4679; decide : ¬ L4679 Bool m3) (claim Bool m3 (by unfold L157; decide))
#print axioms c157_4679_disprove
