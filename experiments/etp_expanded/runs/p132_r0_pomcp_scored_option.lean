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

theorem c3632_338_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L338 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y (op z x))
#print axioms c3632_338_prove

theorem c338_3960_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L3960 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op y (op w x)) := h x y w
  have step1 : (op w w) = (op w (op w w)) := h w w w
  have step2 : (op w (op w w)) = (op (op w w) (op w w)) := h w (op w w) w
  have step3 : (op (op y (op x z)) w) = (op w (op w (op y (op x z)))) := h (op y (op x z)) w w
  have step4 : (op y w) = (op w (op z y)) := h y w z
  have step5 : (op z y) = (op y (op x z)) := h z y x
  have step6 : (op w (op z y)) = (op w (op y (op x z))) := congr (congrArg op rfl) step5
  have step7 : (op w (op y w)) = (op w (op w (op y (op x z)))) := congr (congrArg op rfl) (Eq.trans step4 step6)
  have step8 : (op w w) = (op w (op y w)) := h w w y
  have step9 : (op (op (op y (op x z)) w) (op (op y (op x z)) w)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans (Eq.trans step3 (Eq.symm step7)) (Eq.symm step8))) (Eq.trans (Eq.trans step3 (Eq.symm step7)) (Eq.symm step8))
  have step10 : (op (op (op y (op x z)) w) (op (op y (op x z)) w)) = (op (op (op y (op x z)) w) (op x (op (op y (op x z)) w))) := h (op (op y (op x z)) w) (op (op y (op x z)) w) x
  have step11 : (op x (op (op y (op x z)) w)) = (op x (op w w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step7)) (Eq.symm step8))
  have step12 : (op w x) = (op x (op w w)) := h w x w
  have step13 : (op (op (op y (op x z)) w) (op x (op (op y (op x z)) w))) = (op (op w w) (op w x)) := congr (congrArg op (Eq.trans (Eq.trans step3 (Eq.symm step7)) (Eq.symm step8))) (Eq.trans step11 (Eq.symm step12))
  have step14 : (op x (op w w)) = (op (op w w) (op w x)) := h x (op w w) w
  have step15 : (op y (op w w)) = (op y (op w x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 step2) (Eq.symm step9)) step10) step13) (Eq.symm step14)) (Eq.symm step12))
  have step16 : (op y (op (op y (op x z)) w)) = (op y (op w w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step7)) (Eq.symm step8))
  have step17 : (op y (op (op y (op x z)) w)) = (op (op (op y (op x z)) w) (op x y)) := h y (op (op y (op x z)) w) x
  have step18 : (op (op (op y (op x z)) w) (op x y)) = (op (op (op y (op x z)) w) (op y (op (op y (op x z)) w))) := congr (congrArg op rfl) (Eq.trans (Eq.trans step0 (Eq.symm step15)) (Eq.symm step16))
  have step19 : (op (op (op y (op x z)) w) (op (op y (op x z)) w)) = (op (op (op y (op x z)) w) (op y (op (op y (op x z)) w))) := h (op (op y (op x z)) w) (op (op y (op x z)) w) y
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step15)) (Eq.symm step16)) step17) step18) (Eq.symm step19)) step9) (Eq.symm step2)) (Eq.symm step1)) step8) step7) (Eq.symm step3))
#print axioms c338_3960_prove

theorem c3632_3960_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L3960 A op) := fun A op h => c338_3960_prove A op (c3632_338_prove A op h)
#print axioms c3632_3960_prove

theorem c338_3556_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L3556 A op) := by
  intro A op h x y
  have step0 : (op x y) = (op y (op x x)) := h x y x
  have step1 : (op x x) = (op x (op y x)) := h x x y
  have step2 : (op y (op x x)) = (op y (op x (op y x))) := congr (congrArg op rfl) step1
  have step3 : (op (op y x) y) = (op y (op x (op y x))) := h (op y x) y x
  have step4 : (op (op y x) y) = (op y (op y (op y x))) := h (op y x) y y
  have step5 : (op x y) = (op y (op y x)) := h x y y
  have step6 : (op y (op x y)) = (op y (op y (op y x))) := congr (congrArg op rfl) step5
  have step7 : (op y y) = (op y (op x y)) := h y y x
  have step8 : (op y y) = (op y (op (op y x) y)) := h y y (op y x)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step3)) step4) (Eq.symm step6)) (Eq.symm step7)) step8)
#print axioms c338_3556_prove

theorem c3632_3556_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L3556 A op) := fun A op h => c338_3556_prove A op (c3632_338_prove A op h)
#print axioms c3632_3556_prove

theorem c338_4542_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L4542 A op) := by
  intro A op h x y z
  have step0 : (op x (op y z)) = (op (op y z) (op z x)) := h x (op y z) z
  have step1 : (op (op z x) z) = (op z (op y (op z x))) := h (op z x) z y
  have step2 : (op x y) = (op y (op z x)) := h x y z
  have step3 : (op z (op x y)) = (op z (op y (op z x))) := congr (congrArg op rfl) step2
  have step4 : (op y z) = (op z (op x y)) := h y z x
  have step5 : (op z x) = (op x (op y z)) := h z x y
  have step6 : (op (op (op z x) z) (op x (op y z))) = (op (op y z) (op z x)) := congr (congrArg op (Eq.trans (Eq.trans step1 (Eq.symm step3)) (Eq.symm step4))) (Eq.symm step5)
  have step7 : (op (op (op z x) z) (op (op (op z x) z) (op x (op y z)))) = (op (op y z) (op z x)) := congr (congrArg op (Eq.trans (Eq.trans step1 (Eq.symm step3)) (Eq.symm step4))) (Eq.trans (Eq.trans step6 (Eq.symm step0)) (Eq.symm step5))
  have step8 : (op (op x (op y z)) (op (op z x) z)) = (op (op (op z x) z) (op (op (op z x) z) (op x (op y z)))) := h (op x (op y z)) (op (op z x) z) (op (op z x) z)
  have step9 : (op z (op x (op y z))) = (op (op x (op y z)) (op (op z x) z)) := h z (op x (op y z)) (op z x)
  have step10 : (op z (op x (op y z))) = (op z (op z x)) := congr (congrArg op rfl) (Eq.symm step5)
  have step11 : (op x z) = (op z (op z x)) := h x z z
  have step12 : (op x z) = (op z (op x x)) := h x z x
  have step13 : (op x x) = (op x (op z x)) := h x x z
  have step14 : (op z (op x x)) = (op z (op x (op z x))) := congr (congrArg op rfl) step13
  have step15 : (op (op z x) z) = (op z (op x (op z x))) := h (op z x) z x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step7)) (Eq.symm step8)) (Eq.symm step9)) step10) (Eq.symm step11)) step12) step14) (Eq.symm step15))
#print axioms c338_4542_prove

theorem c3632_4542_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L4542 A op) := fun A op h => c338_4542_prove A op (c3632_338_prove A op h)
#print axioms c3632_4542_prove

theorem c338_4360_prove : (∀ (A : Type) (op : A → A → A), L338 A op → L4360 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h z x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h z x w)))))
#print axioms c338_4360_prove

theorem c3632_4360_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L4360 A op) := fun A op h => c338_4360_prove A op (c3632_338_prove A op h)
#print axioms c3632_4360_prove

theorem c3632_44_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y z)
#print axioms c3632_44_prove

theorem c3632_334_prove : (∀ (A : Type) (op : A → A → A), L3632 A op → L334 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y (op x z))
#print axioms c3632_334_prove

theorem c334_4360_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L4360 A op) := by
  intro A op h w x y z
  have step0 : (op y x) = (op x (op y z)) := h y x z
  have step1 : (op y x) = (op x (op y x)) := h y x x
  have step2 : (op (op x (op w z)) (op y z)) = (op (op y z) (op (op x (op w z)) (op x (op w z)))) := h (op x (op w z)) (op y z) (op x (op w z))
  have step3 : (op w x) = (op x (op w z)) := h w x z
  have step4 : (op w x) = (op x (op w w)) := h w x w
  have step5 : (op x (op w w)) = (op (op w w) (op x w)) := h x (op w w) w
  have step6 : (op x w) = (op w (op x w)) := h x w w
  have step7 : (op w (op w (op x w))) = (op w (op x w)) := congr (congrArg op rfl) (Eq.symm step6)
  have step8 : (op w w) = (op w (op w (op x w))) := h w w (op x w)
  have step9 : (op (op w w) (op x w)) = (op (op w w) (op w w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step6 (Eq.symm step7)) (Eq.symm step8))
  have step10 : (op w (op w w)) = (op (op w w) (op w w)) := h w (op w w) w
  have step11 : (op w w) = (op w (op w w)) := h w w w
  have step12 : (op (op x (op w z)) (op x (op w z))) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step3) step4) step5) step9) (Eq.symm step10)) (Eq.symm step11))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step3) step4) step5) step9) (Eq.symm step10)) (Eq.symm step11))
  have step13 : (op (op y z) (op (op x (op w z)) (op x (op w z)))) = (op (op y z) (op x w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step12 (Eq.symm step10)) (Eq.symm step11)) step8) step7) (Eq.symm step6))
  have step14 : (op x (op y z)) = (op (op y z) (op x w)) := h x (op y z) w
  have step15 : (op x (op (op x (op w z)) (op y z))) = (op x (op y x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step2 step13) (Eq.symm step14)) (Eq.symm step0))
  have step16 : (op (op x (op w z)) x) = (op x (op (op x (op w z)) (op y z))) := h (op x (op w z)) x (op y z)
  have step17 : (op (op x (op w z)) x) = (op x (op (op x (op w z)) (op x (op w z)))) := h (op x (op w z)) x (op x (op w z))
  have step18 : (op x (op (op x (op w z)) (op x (op w z)))) = (op x (op w w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step12 (Eq.symm step10)) (Eq.symm step11))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step0) step1) (Eq.symm step15)) (Eq.symm step16)) step17) step18) (Eq.symm step4)) step3)
#print axioms c334_4360_prove

theorem c44_4360_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4360 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v0 v2))
  exact (derived1 x (op y z) (op w z))
#print axioms c44_4360_prove

theorem c3632_1082_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L1082 A op) := by
  intro claim
  exact (by unfold L1082; decide : ¬ L1082 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_1082_disprove

theorem c3632_2640_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L2640 A op) := by
  intro claim
  exact (by unfold L2640; decide : ¬ L2640 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_2640_disprove

theorem c3632_1942_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L1942 A op) := by
  intro claim
  exact (by unfold L1942; decide : ¬ L1942 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_1942_disprove

theorem c44_3556_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3556 A op) := by
  intro A op h x y
  exact (h x y (op (op y x) y))
#print axioms c44_3556_prove

theorem c44_3960_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3960 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op y (op x z)) w)
#print axioms c44_3960_prove

theorem c3632_2276_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3632 A op → L2276 A op) := by
  intro claim
  exact (by unfold L2276; decide : ¬ L2276 Bool m0) (claim Bool m0 (by unfold L3632; decide))
#print axioms c3632_2276_disprove
