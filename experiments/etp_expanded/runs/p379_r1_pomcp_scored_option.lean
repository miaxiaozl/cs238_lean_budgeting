import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L314 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x z))
def L338 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z x))
def L1369 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z y) x) w))
def L1664 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op z x) x))
def L2336 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op x z))) w)
def L2440 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op y (op z (op w u))) v)
def L2928 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x z)) z) y)
def L3109 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) x) z) y)
def L3494 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op z x) w))
def L3712 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x x) (op x y))
def L4345 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op y (op z x))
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

theorem c3494_2336_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3494 A op → L2336 A op) := by
  intro claim
  exact (by unfold L2336; decide : ¬ L2336 Bool m0) (claim Bool m0 (by unfold L3494; decide))
#print axioms c3494_2336_disprove

theorem c3494_1369_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3494 A op → L1369 A op) := by
  intro claim
  exact (by unfold L1369; decide : ¬ L1369 Bool m0) (claim Bool m0 (by unfold L3494; decide))
#print axioms c3494_1369_disprove

theorem c3494_2440_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3494 A op → L2440 A op) := by
  intro claim
  exact (by unfold L2440; decide : ¬ L2440 Bool m0) (claim Bool m0 (by unfold L3494; decide))
#print axioms c3494_2440_disprove

theorem c3494_3109_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3494 A op → L3109 A op) := by
  intro claim
  exact (by unfold L3109; decide : ¬ L3109 Bool m0) (claim Bool m0 (by unfold L3494; decide))
#print axioms c3494_3109_disprove

theorem c338_4345_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L4345 A op) := by
  intro A op h x y z
  have step0 : (op y x) = (op x (op y y)) := h y x y
  have step1 : (op y x) = (op x (op x y)) := h y x x
  have step2 : (op x y) = (op y (op x x)) := h x y x
  have step3 : (op x (op y (op x x))) = (op x (op x y)) := congr (congrArg op rfl) (Eq.symm step2)
  have step4 : (op (op x x) x) = (op x (op y (op x x))) := h (op x x) x y
  have step5 : (op (op x x) x) = (op x (op x (op x x))) := h (op x x) x x
  have step6 : (op x x) = (op x (op x x)) := h x x x
  have step7 : (op x (op x (op x x))) = (op x (op x x)) := congr (congrArg op rfl) (Eq.symm step6)
  have step8 : (op x (op x x)) = (op (op x x) (op x x)) := h x (op x x) x
  have step9 : (op (op x (op y y)) (op x (op y y))) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step3)) (Eq.symm step4)) step5) step7) (Eq.symm step6))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step3)) (Eq.symm step4)) step5) step7) (Eq.symm step6))
  have step10 : (op (op x (op y y)) (op x (op y y))) = (op (op x (op y y)) (op y (op x (op y y)))) := h (op x (op y y)) (op x (op y y)) y
  have step11 : (op y (op x (op y y))) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step3)) (Eq.symm step4)) step5) step7) (Eq.symm step6))
  have step12 : (op (op x (op y y)) (op y (op x (op y y)))) = (op (op x x) (op x y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step3)) (Eq.symm step4)) step5) step7) (Eq.symm step6))) (Eq.trans step11 (Eq.symm step2))
  have step13 : (op y (op x x)) = (op (op x x) (op x y)) := h y (op x x) x
  have step14 : (op x y) = (op y (op z x)) := h x y z
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step3)) (Eq.symm step4)) step5) step7) step8) (Eq.symm step9)) step10) step12) (Eq.symm step13)) (Eq.symm step2)) step14)
#print axioms c338_4345_prove

theorem c3494_1664_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3494 A op → L1664 A op) := by
  intro claim
  exact (by unfold L1664; decide : ¬ L1664 Bool m0) (claim Bool m0 (by unfold L3494; decide))
#print axioms c3494_1664_disprove

theorem c3494_2928_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3494 A op → L2928 A op) := by
  intro claim
  exact (by unfold L2928; decide : ¬ L2928 Bool m0) (claim Bool m0 (by unfold L3494; decide))
#print axioms c3494_2928_disprove

theorem c41_3712_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3712 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op x x) (op x y))
#print axioms c41_3712_prove

theorem c41_4345_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4345 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y y) y (op z x))
#print axioms c41_4345_prove

theorem c338_3712_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L3712 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h y (op x x) x))) (Eq.symm (h x y x)))))
#print axioms c338_3712_prove

theorem c314_4345_prove : (∀ (A : Type) (op : A → A → A), L314 A op → L4345 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v1)) = (op v2 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v2 v0 (op v1 v0))))
  have derived10 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 (op v4 v4)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (h v1 v0 v2)) (Eq.symm (derived1 v3 v4 v1)))
  exact (Eq.symm (derived10 y z x x y))
#print axioms c314_4345_prove
