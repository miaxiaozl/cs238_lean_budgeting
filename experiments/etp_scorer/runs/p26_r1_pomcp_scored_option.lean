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

theorem c41_3778_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3778 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op y z) (op z z))
#print axioms c41_3778_prove

theorem c41_3622_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3622 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op z y) z))
#print axioms c41_3622_prove

theorem c3605_4595_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4595 A op) := by
  intro A op h x y z
  have step0 : (op (op x x) x) = (op z (op (op x x) z)) := h (op x x) x z
  have step1 : (op z z) = (op x (op (op z z) x)) := h z z x
  have step2 : (op y z) = (op x (op (op z z) x)) := h y z x
  have step3 : (op (op z z) z) = (op (op y z) z) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step4 : (op (op y z) z) = (op x (op (op z z) x)) := h (op y z) z x
  have step5 : (op (op (op x x) x) z) = (op x (op (op z z) x)) := h (op (op x x) x) z x
  have step6 : (op (op x x) x) = (op x (op (op x x) x)) := h (op x x) x x
  have step7 : (op x x) = (op x (op (op x x) x)) := h x x x
  have step8 : (op (op (op x x) x) z) = (op (op x x) z) := congr (congrArg op (Eq.trans step6 (Eq.symm step7))) rfl
  have step9 : (op z (op (op z z) z)) = (op z (op (op x x) z)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step3 step4) (Eq.symm step5)) step8)
  have step10 : (op (op y z) z) = (op z (op (op z z) z)) := h (op y z) z z
  exact (Eq.trans (Eq.trans step0 (Eq.symm step9)) (Eq.symm step10))
#print axioms c3605_4595_prove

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

theorem c3605_3622_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3622 A op) := fun A op h => c41_3622_prove A op (c3605_41_prove A op h)
#print axioms c3605_3622_prove

theorem c3605_3778_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3778 A op) := fun A op h => c41_3778_prove A op (c3605_41_prove A op h)
#print axioms c3605_3778_prove

theorem c41_4523_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4523 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y z) (op y x) x)
#print axioms c41_4523_prove

theorem c3605_4523_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4523 A op) := fun A op h => c41_4523_prove A op (c3605_41_prove A op h)
#print axioms c3605_4523_prove

theorem c41_3584_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3584 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op x x) z))
#print axioms c41_3584_prove

theorem c3605_3584_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3584 A op) := fun A op h => c41_3584_prove A op (c3605_41_prove A op h)
#print axioms c3605_3584_prove

theorem c41_3609_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3609 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op y z) z))
#print axioms c41_3609_prove

theorem c3605_3609_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3609 A op) := fun A op h => c41_3609_prove A op (c3605_41_prove A op h)
#print axioms c3605_3609_prove

theorem c41_4011_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4011 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op z (op y y)) z)
#print axioms c41_4011_prove

theorem c3605_4011_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4011 A op) := fun A op h => c41_4011_prove A op (c3605_41_prove A op h)
#print axioms c3605_4011_prove

theorem c41_4034_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4034 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op z (op z w)) x)
#print axioms c41_4034_prove

theorem c3605_4034_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4034 A op) := fun A op h => c41_4034_prove A op (c3605_41_prove A op h)
#print axioms c3605_4034_prove
