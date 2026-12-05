import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L309 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y x))
def L310 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y y))
def L334 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x z))
def L362 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) y)
def L415 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op x (op y z))))
def L426 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x (op x x))))
def L453 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z (op y w))))
def L579 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op z x))))
def L2205 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op z z))
def L2754 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op z x)) y)
def L3348 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x (op z x)))
def L3464 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op y y) x))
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

theorem c3348_3464_prove : (∀ (A : Type) (op : A → A → A), L3348 A op → L3464 A op) := by
  intro A op h x y
  have step0 : (op x x) = (op x (op x (op (op y y) x))) := h x x (op y y)
  have step1 : (op x (op x (op (op y y) x))) = (op (op x (op (op y y) x)) (op x (op (op y y) x))) := h x (op x (op (op y y) x)) (op y y)
  have step2 : (op y x) = (op x (op y (op y y))) := h y x y
  have step3 : (op y (op y y)) = (op (op y y) (op y (op y y))) := h y (op y y) y
  have step4 : (op x (op y (op y y))) = (op x (op (op y y) (op y (op y y)))) := congr (congrArg op rfl) step3
  have step5 : (op (op y y) x) = (op x (op (op y y) (op y (op y y)))) := h (op y y) x y
  have step6 : (op x (op y x)) = (op x (op (op y y) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step2 step4) (Eq.symm step5))
  have step7 : (op (op (op y y) x) (op x (op (op y y) x))) = (op (op (op y y) x) (op x (op y x))) := congr (congrArg op rfl) (Eq.symm step6)
  have step8 : (op x (op (op y y) x)) = (op (op (op y y) x) (op x (op y x))) := h x (op (op y y) x) y
  have step9 : (op (op x (op (op y y) x)) (op (op (op y y) x) (op x (op (op y y) x)))) = (op (op x (op (op y y) x)) (op x (op (op y y) x))) := congr (congrArg op rfl) (Eq.trans step7 (Eq.symm step8))
  have step10 : (op (op (op y y) x) (op x (op (op y y) x))) = (op (op x (op (op y y) x)) (op (op (op y y) x) (op x (op (op y y) x)))) := h (op (op y y) x) (op x (op (op y y) x)) x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step9)) (Eq.symm step10)) step7) (Eq.symm step8))
#print axioms c3348_3464_prove

theorem c3348_309_prove : (∀ (A : Type) (op : A → A → A), L3348 A op → L309 A op) := by
  intro A op h x y
  have step0 : (op x x) = (op x (op x (op y x))) := h x x y
  have step1 : (op x (op x (op y x))) = (op (op x (op y x)) (op x (op y x))) := h x (op x (op y x)) y
  have step2 : (op x (op y x)) = (op (op y x) (op x (op y x))) := h x (op y x) y
  have step3 : (op (op x (op y x)) (op (op y x) (op x (op y x)))) = (op (op x (op y x)) (op x (op y x))) := congr (congrArg op rfl) (Eq.symm step2)
  have step4 : (op (op y x) (op x (op y x))) = (op (op x (op y x)) (op (op y x) (op x (op y x)))) := h (op y x) (op x (op y x)) x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step3)) (Eq.symm step4)) (Eq.symm step2))
#print axioms c3348_309_prove

theorem c3348_2754_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3348 A op → L2754 A op) := by
  intro claim
  exact (by unfold L2754; decide : ¬ L2754 Bool m0) (claim Bool m0 (by unfold L3348; decide))
#print axioms c3348_2754_disprove

theorem c3348_426_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3348 A op → L426 A op) := by
  intro claim
  exact (by unfold L426; decide : ¬ L426 Bool m0) (claim Bool m0 (by unfold L3348; decide))
#print axioms c3348_426_disprove

theorem c3348_579_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3348 A op → L579 A op) := by
  intro claim
  exact (by unfold L579; decide : ¬ L579 Bool m0) (claim Bool m0 (by unfold L3348; decide))
#print axioms c3348_579_disprove

theorem c3348_453_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3348 A op → L453 A op) := by
  intro claim
  exact (by unfold L453; decide : ¬ L453 Bool m0) (claim Bool m0 (by unfold L3348; decide))
#print axioms c3348_453_disprove

theorem c334_3464_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L3464 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = (op v2 v0) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v2 v0 (op v1 v0))))
  exact (Eq.symm (derived1 x (op y y) x))
#print axioms c334_3464_prove

theorem c3348_2205_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3348 A op → L2205 A op) := by
  intro claim
  exact (by unfold L2205; decide : ¬ L2205 Bool m0) (claim Bool m0 (by unfold L3348; decide))
#print axioms c3348_2205_disprove

theorem c3348_415_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3348 A op → L415 A op) := by
  intro claim
  exact (by unfold L415; decide : ¬ L415 Bool m0) (claim Bool m0 (by unfold L3348; decide))
#print axioms c3348_415_disprove

theorem c309_3464_prove : (∀ (A : Type) (op : A → A → A), L309 A op → L3464 A op) := by
  intro A op h x y
  exact (h x (op y y))
#print axioms c309_3464_prove

theorem c334_362_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L362 A op) := by
  intro A op h x y
  have step0 : (op x x) = (op x (op x x)) := h x x x
  have step1 : (op x (op x x)) = (op (op x x) (op x x)) := h x (op x x) x
  have step2 : (op y x) = (op x (op y x)) := h y x x
  have step3 : (op x (op x (op y x))) = (op x (op y x)) := congr (congrArg op rfl) (Eq.symm step2)
  have step4 : (op x x) = (op x (op x (op y x))) := h x x (op y x)
  have step5 : (op (op x x) (op y x)) = (op (op x x) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step2 (Eq.symm step3)) (Eq.symm step4))
  have step6 : (op y (op x x)) = (op (op x x) (op y x)) := h y (op x x) x
  have step7 : (op (op x y) (op x x)) = (op (op x x) (op (op x y) y)) := h (op x y) (op x x) y
  have step8 : (op x (op x y)) = (op (op x y) (op x x)) := h x (op x y) x
  have step9 : (op x x) = (op x (op x y)) := h x x y
  have step10 : (op y (op (op x x) (op (op x y) y))) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.symm step7) (Eq.symm step8)) (Eq.symm step9))
  have step11 : (op (op x x) y) = (op y (op (op x x) (op (op x y) y))) := h (op x x) y (op (op x y) y)
  have step12 : (op x y) = (op y (op x x)) := h x y x
  have step13 : (op (op x x) y) = (op (op x y) y) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step12))) rfl
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step5)) (Eq.symm step6)) (Eq.symm step10)) (Eq.symm step11)) step13)
#print axioms c334_362_prove
