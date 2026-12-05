import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L39 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y x)
def L412 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op x (op x y))))
def L435 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op x (op z w))))
def L720 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op y z) y)))
def L1487 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op x (op z w)))
def L1955 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y z)) (op w z))
def L2195 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op x x))
def L3118 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) y) z) x)
def L3281 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op y (op y x)))
def L3356 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y (op y y)))
def L3422 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op z y)))
def L4196 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) y) y)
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

theorem c4196_2195_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4196 A op → L2195 A op) := by
  intro claim
  exact (by unfold L2195; decide : ¬ L2195 Bool m0) (claim Bool m0 (by unfold L4196; decide))
#print axioms c4196_2195_disprove

theorem c4196_435_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4196 A op → L435 A op) := by
  intro claim
  exact (by unfold L435; decide : ¬ L435 Bool m0) (claim Bool m0 (by unfold L4196; decide))
#print axioms c4196_435_disprove

theorem c4196_412_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4196 A op → L412 A op) := by
  intro claim
  exact (by unfold L412; decide : ¬ L412 Bool m0) (claim Bool m0 (by unfold L4196; decide))
#print axioms c4196_412_disprove

theorem c4196_1955_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4196 A op → L1955 A op) := by
  intro claim
  exact (by unfold L1955; decide : ¬ L1955 Bool m0) (claim Bool m0 (by unfold L4196; decide))
#print axioms c4196_1955_disprove

theorem c4196_720_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4196 A op → L720 A op) := by
  intro claim
  exact (by unfold L720; decide : ¬ L720 Bool m0) (claim Bool m0 (by unfold L4196; decide))
#print axioms c4196_720_disprove

theorem c4196_1487_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4196 A op → L1487 A op) := by
  intro claim
  exact (by unfold L1487; decide : ¬ L1487 Bool m0) (claim Bool m0 (by unfold L4196; decide))
#print axioms c4196_1487_disprove

theorem c4196_3118_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4196 A op → L3118 A op) := by
  intro claim
  exact (by unfold L3118; decide : ¬ L3118 Bool m0) (claim Bool m0 (by unfold L4196; decide))
#print axioms c4196_3118_disprove

theorem c4196_39_prove : (∀ (A : Type) (op : A → A → A), L4196 A op → L39 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v1) v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v1 v0)))) (Eq.symm (h v1 v1 (op v0 v0))))
  have derived6 : ∀ v0 v1 : A, (op v0 v1) = (op v1 v1) := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (derived1 (op v0 v0) v1))
  exact (Eq.symm (derived6 y x))
#print axioms c4196_39_prove

theorem c3356_3422_prove : (∀ (A : Type) (op : A → A → A), L3356 A op → L3422 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op y (op y y))) := h x y
  have step1 : (op z (op z y)) = (op (op z y) (op (op z y) (op (op z y) (op z y)))) := h z (op z y)
  have step2 : (op (op z (op z (op z y))) (op z y)) = (op (op z y) (op (op z y) (op (op z y) (op z y)))) := h (op z (op z (op z y))) (op z y)
  have step3 : (op z y) = (op y (op y (op y y))) := h z y
  have step4 : (op (op z (op z (op z y))) (op z y)) = (op (op z (op z (op z y))) (op x y)) := congr (congrArg op rfl) (Eq.trans step3 (Eq.symm step0))
  have step5 : (op (op z (op z (op z y))) (op x y)) = (op (op x y) (op (op x y) (op (op x y) (op x y)))) := h (op z (op z (op z y))) (op x y)
  have step6 : (op x (op x y)) = (op (op x y) (op (op x y) (op (op x y) (op x y)))) := h x (op x y)
  have step7 : (op y y) = (op y (op y (op y y))) := h y y
  have step8 : (op x (op y y)) = (op x (op x y)) := congr (congrArg op rfl) (Eq.trans step7 (Eq.symm step0))
  have step9 : (op x (op y y)) = (op (op y y) (op (op y y) (op (op y y) (op y y)))) := h x (op y y)
  have step10 : (op y (op y y)) = (op (op y y) (op (op y y) (op (op y y) (op y y)))) := h y (op y y)
  have step11 : (op y (op z (op z y))) = (op y (op y (op y y))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 (Eq.symm step2)) step4) step5) (Eq.symm step6)) (Eq.symm step8)) step9) (Eq.symm step10))
  have step12 : (op y (op z (op z y))) = (op (op z (op z y)) (op (op z (op z y)) (op (op z (op z y)) (op z (op z y))))) := h y (op z (op z y))
  have step13 : (op z (op z (op z y))) = (op (op z (op z y)) (op (op z (op z y)) (op (op z (op z y)) (op z (op z y))))) := h z (op z (op z y))
  exact (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step11)) step12) (Eq.symm step13))
#print axioms c3356_3422_prove
