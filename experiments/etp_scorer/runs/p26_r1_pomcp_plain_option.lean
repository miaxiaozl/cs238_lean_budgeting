import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L348 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y z))
def L352 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z z))
def L3584 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x x) z))
def L3605 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y y) z))
def L3609 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y z) z))
def L3622 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z y) z))
def L3778 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op z z))
def L4011 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y y)) z)
def L4034 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op z w)) x)
def L4523 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op y x) x)
def L4595 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) x) = (op (op y z) z)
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

theorem c3605_3609_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3609 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v0)) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 (op v3 v3) v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived7 z (op y z) x y))
#print axioms c3605_3609_prove

theorem c3605_4011_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4011 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op x (op (op y y) x)) := h x y x
  have step1 : (op y y) = (op x (op (op y y) x)) := h y y x
  have step2 : (op (op x x) x) = (op x (op (op x x) x)) := h (op x x) x x
  have step3 : (op (op y y) x) = (op x (op (op x x) x)) := h (op y y) x x
  have step4 : (op x (op (op x x) x)) = (op x (op (op y y) x)) := congr (congrArg op rfl) (Eq.trans step2 (Eq.symm step3))
  have step5 : (op x (op y y)) = (op x (op (op y y) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step1 (Eq.symm step4)) (Eq.symm step3))
  have step6 : (op x (op y y)) = (op x (op (op (op y y) (op y y)) x)) := h x (op y y) x
  have step7 : (op z (op y y)) = (op x (op (op (op y y) (op y y)) x)) := h z (op y y) x
  have step8 : (op z z) = (op x (op (op z z) x)) := h z z x
  have step9 : (op (op z (op y y)) z) = (op x (op (op z z) x)) := h (op z (op y y)) z x
  have step10 : (op (op z z) (op z (op y y))) = (op (op (op z (op y y)) z) (op z (op y y))) := congr (congrArg op (Eq.trans step8 (Eq.symm step9))) rfl
  have step11 : (op (op (op z (op y y)) z) (op z (op y y))) = (op x (op (op (op z (op y y)) (op z (op y y))) x)) := h (op (op z (op y y)) z) (op z (op y y)) x
  have step12 : (op (op z (op y y)) (op z (op y y))) = (op (op y y) (op y y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step7 (Eq.symm step6)) step5) (Eq.symm step1))) (Eq.trans (Eq.trans (Eq.trans step7 (Eq.symm step6)) step5) (Eq.symm step1))
  have step13 : (op (op (op z (op y y)) (op z (op y y))) x) = (op (op (op y y) (op y y)) x) := congr (congrArg op step12) rfl
  have step14 : (op x (op (op (op z (op y y)) (op z (op y y))) x)) = (op x (op (op (op y y) (op y y)) x)) := congr (congrArg op rfl) step13
  have step15 : (op (op z (op y y)) (op (op z z) (op z (op y y)))) = (op (op y y) (op y y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step7 (Eq.symm step6)) step5) (Eq.symm step1))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step10 step11) step14) (Eq.symm step6)) step5) (Eq.symm step1))
  have step16 : (op (op (op z (op y y)) z) z) = (op (op z (op y y)) (op (op z z) (op z (op y y)))) := h (op (op z (op y y)) z) z (op z (op y y))
  have step17 : (op (op (op z (op y y)) z) z) = (op x (op (op z z) x)) := h (op (op z (op y y)) z) z x
  have step18 : (op (op (op y y) (op y y)) x) = (op (op z z) x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.symm step15) (Eq.symm step16)) step17) (Eq.symm step8))) rfl
  have step19 : (op x (op (op (op y y) (op y y)) x)) = (op x (op (op z z) x)) := congr (congrArg op rfl) step18
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step5)) step6) step19) (Eq.symm step9))
#print axioms c3605_4011_prove

theorem c3605_41_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L41 A op) := by
  intro A op h x y z
  have step0 : (op x x) = (op x (op (op x x) x)) := h x x x
  have step1 : (op (op x x) x) = (op x (op (op x x) x)) := h (op x x) x x
  have step2 : (op (op x x) x) = (op (op y z) (op (op x x) (op y z))) := h (op x x) x (op y z)
  have step3 : (op z z) = (op x (op (op z z) x)) := h z z x
  have step4 : (op y z) = (op x (op (op z z) x)) := h y z x
  have step5 : (op (op z z) (op y z)) = (op (op y z) (op y z)) := congr (congrArg op (Eq.trans step3 (Eq.symm step4))) rfl
  have step6 : (op (op y z) (op y z)) = (op (op x x) (op (op (op y z) (op y z)) (op x x))) := h (op y z) (op y z) (op x x)
  have step7 : (op (op x x) (op y z)) = (op (op x x) (op (op (op y z) (op y z)) (op x x))) := h (op x x) (op y z) (op x x)
  have step8 : (op (op y z) (op (op z z) (op y z))) = (op (op y z) (op (op x x) (op y z))) := congr (congrArg op rfl) (Eq.trans (Eq.trans step5 step6) (Eq.symm step7))
  have step9 : (op (op x x) z) = (op (op y z) (op (op z z) (op y z))) := h (op x x) z (op y z)
  have step10 : (op (op x x) z) = (op x (op (op z z) x)) := h (op x x) z x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step1)) step2) (Eq.symm step8)) (Eq.symm step9)) step10) (Eq.symm step4))
#print axioms c3605_41_prove

theorem c41_3584_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3584 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op x x) z))
#print axioms c41_3584_prove

theorem c3605_3584_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3584 A op) := fun A op h => c41_3584_prove A op (c3605_41_prove A op h)
#print axioms c3605_3584_prove

theorem c41_3622_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3622 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op z y) z))
#print axioms c41_3622_prove

theorem c3605_3622_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3622 A op) := fun A op h => c41_3622_prove A op (c3605_41_prove A op h)
#print axioms c3605_3622_prove

theorem c41_4595_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4595 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 (op x x) x (op y z) z)
#print axioms c41_4595_prove

theorem c3605_4595_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4595 A op) := fun A op h => c41_4595_prove A op (c3605_41_prove A op h)
#print axioms c3605_4595_prove

theorem c41_3778_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3778 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op y z) (op z z))
#print axioms c41_3778_prove

theorem c3605_3778_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3778 A op) := fun A op h => c41_3778_prove A op (c3605_41_prove A op h)
#print axioms c3605_3778_prove

theorem c41_4523_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4523 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y z) (op y x) x)
#print axioms c41_4523_prove

theorem c3605_4523_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4523 A op) := fun A op h => c41_4523_prove A op (c3605_41_prove A op h)
#print axioms c3605_4523_prove

theorem c41_4034_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4034 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op z (op z w)) x)
#print axioms c41_4034_prove

theorem c3605_4034_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4034 A op) := fun A op h => c41_4034_prove A op (c3605_41_prove A op h)
#print axioms c3605_4034_prove
