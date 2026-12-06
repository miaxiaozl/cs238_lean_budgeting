import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L334 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x z))
def L338 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z x))
def L1082 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x (op y x)) x))
def L1942 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op x y))
def L2276 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y (op z x))) w)
def L2640 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op (op z w) u)) z)
def L3556 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op (op y x) y))
def L3632 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op z w) u))
def L3960 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op x z)) w)
def L4360 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op x (op w z))
def L4542 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op z x) z)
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

theorem c3632_4360_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L4360 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x (op y z) x (op w z))
#print axioms c3632_4360_prove

theorem c3632_4542_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L4542 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x (op y z) (op z x) z)
#print axioms c3632_4542_prove

theorem c3632_334_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L334 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y (op x z))
#print axioms c3632_334_prove

theorem c334_3960_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L3960 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op y (op x y)) := h x y y
  have step1 : (op y (op x y)) = (op (op x y) (op y (op x z))) := h y (op x y) (op x z)
  have step2 : (op x y) = (op y (op x z)) := h x y z
  have step3 : (op (op x y) (op y (op x z))) = (op (op y (op x z)) (op y (op x z))) := congr (congrArg op step2) rfl
  have step4 : (op (op x y) (op x y)) = (op (op y (op x z)) (op y (op x z))) := congr (congrArg op step2) step2
  have step5 : (op x (op x y)) = (op (op x y) (op x y)) := h x (op x y) y
  have step6 : (op x x) = (op x (op x y)) := h x x y
  have step7 : (op x x) = (op x (op x w)) := h x x w
  have step8 : (op x (op x w)) = (op (op x w) (op x w)) := h x (op x w) w
  have step9 : (op x w) = (op w (op x w)) := h x w w
  have step10 : (op w (op w (op x w))) = (op w (op x w)) := congr (congrArg op rfl) (Eq.symm step9)
  have step11 : (op w w) = (op w (op w (op x w))) := h w w (op x w)
  have step12 : (op (op x w) (op x w)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans (Eq.trans step9 (Eq.symm step10)) (Eq.symm step11))) (Eq.trans (Eq.trans step9 (Eq.symm step10)) (Eq.symm step11))
  have step13 : (op w (op w w)) = (op (op w w) (op w w)) := h w (op w w) w
  have step14 : (op w w) = (op w (op w w)) := h w w w
  have step15 : (op (op y (op x z)) (op y (op x z))) = (op (op y (op x z)) (op (op y (op x z)) (op (op y (op x z)) w))) := h (op y (op x z)) (op y (op x z)) (op (op y (op x z)) w)
  have step16 : (op (op y (op x z)) (op (op y (op x z)) w)) = (op (op (op y (op x z)) w) (op (op y (op x z)) w)) := h (op y (op x z)) (op (op y (op x z)) w) w
  have step17 : (op (op y (op x z)) (op (op y (op x z)) (op (op y (op x z)) w))) = (op (op y (op x z)) (op (op (op y (op x z)) w) (op (op y (op x z)) w))) := congr (congrArg op rfl) step16
  have step18 : (op (op (op y (op x z)) w) (op y (op x z))) = (op (op y (op x z)) (op (op (op y (op x z)) w) (op (op y (op x z)) w))) := h (op (op y (op x z)) w) (op y (op x z)) (op (op y (op x z)) w)
  have step19 : (op (op (op y (op x z)) w) (op x y)) = (op (op (op y (op x z)) w) (op y (op x z))) := congr (congrArg op rfl) step2
  have step20 : (op x (op (op y (op x z)) w)) = (op (op (op y (op x z)) w) (op x y)) := h x (op (op y (op x z)) w) y
  have step21 : (op (op y (op x z)) x) = (op x (op (op y (op x z)) w)) := h (op y (op x z)) x w
  have step22 : (op w (op w w)) = (op w (op (op y (op x z)) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step14 step13) (Eq.symm step12)) (Eq.symm step8)) (Eq.symm step7)) step6) step5) step4) step15) step17) (Eq.symm step18)) (Eq.symm step19)) (Eq.symm step20)) (Eq.symm step21))
  have step23 : (op (op y (op x z)) w) = (op w (op (op y (op x z)) x)) := h (op y (op x z)) w x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) step3) (Eq.symm step4)) (Eq.symm step5)) (Eq.symm step6)) step7) step8) step12) (Eq.symm step13)) step22) (Eq.symm step23))
#print axioms c334_3960_prove

theorem c3632_3960_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L3960 A op) := fun A op h => c334_3960_prove A op (c3632_334_prove A op h)
#print axioms c3632_3960_prove

theorem c334_3556_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L3556 A op) := by
  intro A op h x y
  have step0 : (op x y) = (op y (op x x)) := h x y x
  have step1 : (op y x) = (op x (op y x)) := h y x x
  have step2 : (op x (op x (op y x))) = (op x (op y x)) := congr (congrArg op rfl) (Eq.symm step1)
  have step3 : (op x x) = (op x (op x (op y x))) := h x x (op y x)
  have step4 : (op y (op y x)) = (op y (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step1 (Eq.symm step2)) (Eq.symm step3))
  have step5 : (op y (op y x)) = (op (op y x) (op y x)) := h y (op y x) x
  have step6 : (op (op y x) (op y x)) = (op (op y x) (op (op y x) y)) := h (op y x) (op y x) y
  have step7 : (op (op y x) (op (op y x) y)) = (op (op (op y x) y) (op (op y x) y)) := h (op y x) (op (op y x) y) y
  have step8 : (op (op y x) y) = (op y (op (op y x) y)) := h (op y x) y y
  have step9 : (op (op (op y x) y) (op (op y x) y)) = (op (op y (op (op y x) y)) (op y (op (op y x) y))) := congr (congrArg op step8) step8
  have step10 : (op y (op y (op (op y x) y))) = (op (op y (op (op y x) y)) (op y (op (op y x) y))) := h y (op y (op (op y x) y)) (op (op y x) y)
  have step11 : (op y (op y (op (op y x) y))) = (op (op y (op (op y x) y)) (op y x)) := h y (op y (op (op y x) y)) x
  have step12 : (op x x) = (op x (op x x)) := h x x x
  have step13 : (op x (op x x)) = (op (op x x) (op x x)) := h x (op x x) x
  have step14 : (op (op x x) (op y x)) = (op (op x x) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step1 (Eq.symm step2)) (Eq.symm step3))
  have step15 : (op y (op x x)) = (op (op x x) (op y x)) := h y (op x x) x
  have step16 : (op y y) = (op y (op y x)) := h y y x
  have step17 : (op (op y (op (op y x) y)) (op y x)) = (op (op (op y x) y) (op y y)) := congr (congrArg op (Eq.symm step8)) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 (Eq.symm step2)) (Eq.symm step3)) step12) step13) (Eq.symm step14)) (Eq.symm step15)) (Eq.symm step4)) (Eq.symm step16))
  have step18 : (op y (op (op y x) y)) = (op (op (op y x) y) (op y y)) := h y (op (op y x) y) y
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step4)) step5) step6) step7) step9) (Eq.symm step10)) step11) step17) (Eq.symm step18))
#print axioms c334_3556_prove

theorem c3632_3556_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L3556 A op) := fun A op h => c334_3556_prove A op (c3632_334_prove A op h)
#print axioms c3632_3556_prove

theorem c3632_2276_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L2276 A op) := by
  intro claim
  exact (by unfold L2276; decide : ¬ L2276 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_2276_disprove

theorem c3632_1082_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L1082 A op) := by
  intro claim
  exact (by unfold L1082; decide : ¬ L1082 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_1082_disprove

theorem c3632_338_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L338 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y (op z x))
#print axioms c3632_338_prove

theorem c3632_1942_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L1942 A op) := by
  intro claim
  exact (by unfold L1942; decide : ¬ L1942 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_1942_disprove

theorem c3632_2640_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L2640 A op) := by
  intro claim
  exact (by unfold L2640; decide : ¬ L2640 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_2640_disprove
