import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L318 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z x))
def L333 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op x y))
def L336 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y y))
def L339 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z y))
def L343 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x y))
def L3363 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z (op x y)))
def L3566 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z x) y))
def L3769 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op x y))
def L4179 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) y) y)
def L4340 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op x (op z y))
def L4380 (A : Type) (op : A → A → A) := ∀ x : A, (op x (op x x)) = (op (op x x) x)
def L4512 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x y) z)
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

theorem c339_4512_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L4512 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v1 (op v3 v1) v2))
  exact (Eq.symm (derived6 (op x y) z x y))
#print axioms c339_4512_prove

theorem c336_4380_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L4380 A op) := by
  intro A op h x
  exact (Eq.symm (h (op x x) x))
#print axioms c336_4380_prove

theorem c343_3363_prove : (∀ (A : Type) (op : A → A → A), L343 A op → L3363 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h x y z)))) (Eq.symm (h x y y)))))
#print axioms c343_3363_prove

theorem c339_4340_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L4340 A op) := by
  intro A op h x y z
  have step0 : (op z y) = (op y (op x y)) := h z y x
  have step1 : (op y y) = (op y (op x y)) := h y y x
  have step2 : (op x (op z y)) = (op x (op y y)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step1))
  exact (Eq.symm step2)
#print axioms c339_4340_prove

theorem c336_3769_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L3769 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op y y)) := h x y
  have step1 : (op y (op y y)) = (op (op y y) (op (op y y) (op y y))) := h y (op y y)
  have step2 : (op x (op y y)) = (op (op y y) (op (op y y) (op y y))) := h x (op y y)
  have step3 : (op y y) = (op y (op y y)) := h y y
  have step4 : (op x (op y y)) = (op x (op x y)) := congr (congrArg op rfl) (Eq.trans step3 (Eq.symm step0))
  have step5 : (op x (op x y)) = (op (op x y) (op (op x y) (op x y))) := h x (op x y)
  have step6 : (op (op y z) (op x y)) = (op (op x y) (op (op x y) (op x y))) := h (op y z) (op x y)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step2)) step4) step5) (Eq.symm step6))
#print axioms c336_3769_prove

theorem c336_333_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L333 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1))) (Eq.symm (h v2 v1)))
  have derived5 : ∀ v0 v1 v2 : A, (op v0 (op v1 v0)) = (op v2 v0) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 v0 v0 v1))) (Eq.symm (h v2 v0)))
  exact (Eq.symm (derived5 y x x))
#print axioms c336_333_prove

theorem c336_3363_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L3363 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op y y)) := h x y
  have step1 : (op y (op y y)) = (op (op y y) (op (op y y) (op y y))) := h y (op y y)
  have step2 : (op x (op y y)) = (op (op y y) (op (op y y) (op y y))) := h x (op y y)
  have step3 : (op y y) = (op y (op y y)) := h y y
  have step4 : (op x (op y y)) = (op x (op x y)) := congr (congrArg op rfl) (Eq.trans step3 (Eq.symm step0))
  have step5 : (op x (op x y)) = (op (op x y) (op (op x y) (op x y))) := h x (op x y)
  have step6 : (op (op y (op z (op x y))) (op x y)) = (op (op x y) (op (op x y) (op x y))) := h (op y (op z (op x y))) (op x y)
  have step7 : (op z (op x y)) = (op (op x y) (op (op x y) (op x y))) := h z (op x y)
  have step8 : (op (op y (op z (op x y))) (op x y)) = (op (op y (op z (op x y))) (op z (op x y))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step2)) step4) step5) (Eq.symm step7))
  have step9 : (op (op y (op z (op x y))) (op z (op x y))) = (op (op z (op x y)) (op (op z (op x y)) (op z (op x y)))) := h (op y (op z (op x y))) (op z (op x y))
  have step10 : (op y (op z (op x y))) = (op (op z (op x y)) (op (op z (op x y)) (op z (op x y)))) := h y (op z (op x y))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step2)) step4) step5) (Eq.symm step6)) step8) step9) (Eq.symm step10))
#print axioms c336_3363_prove

theorem c339_3769_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L3769 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v1 (op v3 v1) v2))
  exact (derived6 x y (op y z) x)
#print axioms c339_3769_prove

theorem c336_3566_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L3566 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1))) (Eq.symm (h v2 v1)))
  have derived5 : ∀ v0 v1 v2 : A, (op v0 (op v1 v0)) = (op v2 v0) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 v0 v0 v1))) (Eq.symm (h v2 v0)))
  exact (Eq.symm (derived5 y (op z x) x))
#print axioms c336_3566_prove

theorem c336_318_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L318 A op) := by
  intro A op h x y z
  have step0 : (op x x) = (op x (op x x)) := h x x
  have step1 : (op x (op x x)) = (op (op x x) (op (op x x) (op x x))) := h x (op x x)
  have step2 : (op y (op x x)) = (op (op x x) (op (op x x) (op x x))) := h y (op x x)
  have step3 : (op z x) = (op x (op x x)) := h z x
  have step4 : (op y (op x x)) = (op y (op z x)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step3))
  exact (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step2)) step4)
#print axioms c336_318_prove

theorem c336_4340_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L4340 A op) := by
  intro A op h x y z
  have step0 : (op z y) = (op y (op y y)) := h z y
  have step1 : (op y y) = (op y (op y y)) := h y y
  have step2 : (op x (op z y)) = (op x (op y y)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step1))
  exact (Eq.symm step2)
#print axioms c336_4340_prove

theorem c339_4380_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L4380 A op) := by
  intro A op h x
  exact (Eq.symm (h (op x x) x x))
#print axioms c339_4380_prove

theorem c336_4512_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L4512 A op) := by
  intro A op h x y z
  have step0 : (op x (op y z)) = (op (op y z) (op (op y z) (op y z))) := h x (op y z)
  have step1 : (op (op x (op y z)) (op y z)) = (op (op y z) (op (op y z) (op y z))) := h (op x (op y z)) (op y z)
  have step2 : (op y z) = (op z (op z z)) := h y z
  have step3 : (op (op x y) z) = (op z (op z z)) := h (op x y) z
  have step4 : (op (op x (op y z)) (op y z)) = (op (op x (op y z)) (op (op x y) z)) := congr (congrArg op rfl) (Eq.trans step2 (Eq.symm step3))
  have step5 : (op (op x (op y z)) (op (op x y) z)) = (op (op (op x y) z) (op (op (op x y) z) (op (op x y) z))) := h (op x (op y z)) (op (op x y) z)
  have step6 : (op z (op (op x y) z)) = (op (op (op x y) z) (op (op (op x y) z) (op (op x y) z))) := h z (op (op x y) z)
  have step7 : (op z z) = (op z (op z z)) := h z z
  have step8 : (op z (op (op x y) z)) = (op z (op z z)) := congr (congrArg op rfl) (Eq.trans step3 (Eq.symm step7))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step1)) step4) step5) (Eq.symm step6)) step8) (Eq.symm step3))
#print axioms c336_4512_prove

theorem c343_333_prove : (∀ (A : Type) (op : A → A → A), L343 A op → L333 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c343_333_prove

theorem c336_343_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L343 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op y y)) := h x y
  have step1 : (op y (op y y)) = (op (op y y) (op (op y y) (op y y))) := h y (op y y)
  have step2 : (op x (op y y)) = (op (op y y) (op (op y y) (op y y))) := h x (op y y)
  have step3 : (op y y) = (op y (op y y)) := h y y
  have step4 : (op x (op y y)) = (op x (op x y)) := congr (congrArg op rfl) (Eq.trans step3 (Eq.symm step0))
  have step5 : (op x (op x y)) = (op (op x y) (op (op x y) (op x y))) := h x (op x y)
  have step6 : (op z (op x y)) = (op (op x y) (op (op x y) (op x y))) := h z (op x y)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) (Eq.symm step2)) step4) step5) (Eq.symm step6))
#print axioms c336_343_prove

theorem c339_3363_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L3363 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op x y)) := h x y x
  have step1 : (op y (op x y)) = (op (op x y) (op x (op x y))) := h y (op x y) x
  have step2 : (op z (op x y)) = (op (op x y) (op x (op x y))) := h z (op x y) x
  have step3 : (op x (op x y)) = (op (op x y) (op x (op x y))) := h x (op x y) x
  have step4 : (op z (op z (op x y))) = (op z (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step2 (Eq.symm step1)) (Eq.symm step0))
  have step5 : (op (op x y) (op x (op x y))) = (op (op z (op x y)) (op z (op z (op x y)))) := congr (congrArg op (Eq.trans (Eq.trans step0 step1) (Eq.symm step2))) (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step4))
  have step6 : (op y (op z (op x y))) = (op (op z (op x y)) (op z (op z (op x y)))) := h y (op z (op x y)) z
  exact (Eq.trans (Eq.trans (Eq.trans step0 step1) step5) (Eq.symm step6))
#print axioms c339_3363_prove

theorem c339_3566_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L3566 A op) := by
  intro A op h x y z
  exact (h x y (op z x))
#print axioms c339_3566_prove

theorem c339_333_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L333 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c339_333_prove

theorem c343_3769_prove : (∀ (A : Type) (op : A → A → A), L343 A op → L3769 A op) := by
  intro A op h x y z
  exact (h x y (op y z))
#print axioms c343_3769_prove

theorem c336_339_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L339 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1))) (Eq.symm (h v2 v1)))
  have derived5 : ∀ v0 v1 v2 : A, (op v0 (op v1 v0)) = (op v2 v0) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 v0 v0 v1))) (Eq.symm (h v2 v0)))
  exact (Eq.symm (derived5 y z x))
#print axioms c336_339_prove

theorem c318_4340_prove : (∀ (A : Type) (op : A → A → A), L318 A op → L4340 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h y x z)))))
#print axioms c318_4340_prove

theorem c336_4179_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L4179 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1))) (Eq.symm (h v2 v1)))
  exact (derived1 x y (op (op y z) y))
#print axioms c336_4179_prove
