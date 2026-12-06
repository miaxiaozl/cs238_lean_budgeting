import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L314 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x z))
def L334 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x z))
def L874 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x x) (op y z)))
def L1121 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op y x)) z))
def L2142 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) y) (op z z))
def L2172 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) x) (op z w))
def L2469 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y y) y)) x)
def L2929 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x z)) z) z)
def L3839 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op x w))
def L4527 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op y y) x)
def L4652 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) x) = (op (op z w) w)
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

theorem c4652_2929_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4652 A op → L2929 A op) := by
  intro claim
  exact (by unfold L2929; decide : ¬ L2929 Bool m0) (claim Bool m0 (by unfold L4652; decide))
#print axioms c4652_2929_disprove

theorem c46_4527_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4527 A op) := by
  intro A op h x y z
  exact (h x x (op y z) (op y y))
#print axioms c46_4527_prove

theorem c4652_2142_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4652 A op → L2142 A op) := by
  intro claim
  exact (by unfold L2142; decide : ¬ L2142 Bool m0) (claim Bool m0 (by unfold L4652; decide))
#print axioms c4652_2142_disprove

theorem c4652_2469_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4652 A op → L2469 A op) := by
  intro claim
  exact (by unfold L2469; decide : ¬ L2469 Bool m0) (claim Bool m0 (by unfold L4652; decide))
#print axioms c4652_2469_disprove

theorem c4652_2172_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4652 A op → L2172 A op) := by
  intro claim
  exact (by unfold L2172; decide : ¬ L2172 Bool m0) (claim Bool m0 (by unfold L4652; decide))
#print axioms c4652_2172_disprove

theorem c46_3839_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3839 A op) := by
  intro A op h w x y z
  exact (h (op x w) x y (op z w))
#print axioms c46_3839_prove

theorem c4652_1121_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4652 A op → L1121 A op) := by
  intro claim
  exact (by unfold L1121; decide : ¬ L1121 Bool m0) (claim Bool m0 (by unfold L4652; decide))
#print axioms c4652_1121_disprove

theorem c4652_874_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4652 A op → L874 A op) := by
  intro claim
  exact (by unfold L874; decide : ¬ L874 Bool m0) (claim Bool m0 (by unfold L4652; decide))
#print axioms c4652_874_disprove

theorem c334_4527_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L4527 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = (op v2 v0) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v2 v0 (op v1 v0))))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = (op (op v1 v3) v0) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v3)))) (derived1 v0 v2 (op v1 v3)))
  exact (derived8 x y z y)
#print axioms c334_4527_prove

theorem c334_3839_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L3839 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op y (op x w)) := h x y w
  have step1 : (op x (op z w)) = (op (op z w) (op x w)) := h x (op z w) w
  have step2 : (op z x) = (op x (op z w)) := h z x w
  have step3 : (op z x) = (op x (op z x)) := h z x x
  have step4 : (op (op x w) (op z w)) = (op (op z w) (op (op x w) (op x w))) := h (op x w) (op z w) (op x w)
  have step5 : (op x w) = (op w (op x w)) := h x w w
  have step6 : (op w (op w (op x w))) = (op w (op x w)) := congr (congrArg op rfl) (Eq.symm step5)
  have step7 : (op w w) = (op w (op w (op x w))) := h w w (op x w)
  have step8 : (op (op x w) (op x w)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans (Eq.trans step5 (Eq.symm step6)) (Eq.symm step7))) (Eq.trans (Eq.trans step5 (Eq.symm step6)) (Eq.symm step7))
  have step9 : (op w (op w w)) = (op (op w w) (op w w)) := h w (op w w) w
  have step10 : (op w w) = (op w (op w w)) := h w w w
  have step11 : (op (op z w) (op (op x w) (op x w))) = (op (op z w) (op x w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step8 (Eq.symm step9)) (Eq.symm step10)) step7) step6) (Eq.symm step5))
  have step12 : (op x (op (op x w) (op z w))) = (op x (op z x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step4 step11) (Eq.symm step1)) (Eq.symm step2))
  have step13 : (op (op x w) x) = (op x (op (op x w) (op z w))) := h (op x w) x (op z w)
  have step14 : (op (op x w) x) = (op x (op (op x w) (op x w))) := h (op x w) x (op x w)
  have step15 : (op x (op (op x w) (op x w))) = (op x (op w w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step8 (Eq.symm step9)) (Eq.symm step10))
  have step16 : (op x (op w w)) = (op (op w w) (op x w)) := h x (op w w) w
  have step17 : (op (op w w) (op x w)) = (op (op w w) (op w w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step5 (Eq.symm step6)) (Eq.symm step7))
  have step18 : (op w (op (op x w) (op x w))) = (op w (op x w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step8 (Eq.symm step9)) (Eq.symm step10)) step7) step6) (Eq.symm step5))
  have step19 : (op (op x w) w) = (op w (op (op x w) (op x w))) := h (op x w) w (op x w)
  have step20 : (op (op x w) w) = (op w (op (op x w) (op z w))) := h (op x w) w (op z w)
  have step21 : (op w (op (op x w) (op z w))) = (op w (op z x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step4 step11) (Eq.symm step1)) (Eq.symm step2))
  have step22 : (op z w) = (op w (op z x)) := h z w x
  have step23 : (op (op (op z w) (op x w)) (op (op z w) (op x w))) = (op (op z w) (op x w)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step1) (Eq.symm step2)) step3) (Eq.symm step12)) (Eq.symm step13)) step14) step15) step16) step17) (Eq.symm step9)) (Eq.symm step10)) step7) step6) (Eq.symm step18)) (Eq.symm step19)) step20) step21) (Eq.symm step22))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step1) (Eq.symm step2)) step3) (Eq.symm step12)) (Eq.symm step13)) step14) step15) step16) step17) (Eq.symm step9)) (Eq.symm step10)) step7) step6) (Eq.symm step5))
  have step24 : (op y (op (op (op z w) (op x w)) (op (op z w) (op x w)))) = (op y (op x w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step23 (Eq.symm step1)) (Eq.symm step2)) step3) (Eq.symm step12)) (Eq.symm step13)) step14) step15) step16) step17) (Eq.symm step9)) (Eq.symm step10)) step7) step6) (Eq.symm step5))
  have step25 : (op (op (op z w) (op x w)) y) = (op y (op (op (op z w) (op x w)) (op (op z w) (op x w)))) := h (op (op z w) (op x w)) y (op (op z w) (op x w))
  have step26 : (op (op (op z w) (op x w)) y) = (op (op z w) y) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step1) (Eq.symm step2)) step3) (Eq.symm step12)) (Eq.symm step13)) step14) step15) step16) step17) (Eq.symm step9)) (Eq.symm step10)) step7) step6) (Eq.symm step18)) (Eq.symm step19)) step20) step21) (Eq.symm step22))) rfl
  have step27 : (op (op z w) y) = (op y (op (op z w) (op x w))) := h (op z w) y (op x w)
  have step28 : (op y (op (op z w) (op x w))) = (op (op (op z w) (op x w)) (op y (op (op z w) (op x w)))) := h y (op (op z w) (op x w)) (op (op z w) (op x w))
  have step29 : (op (op (op z w) (op x w)) (op y (op (op z w) (op x w)))) = (op (op x w) (op (op z w) y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step1) (Eq.symm step2)) step3) (Eq.symm step12)) (Eq.symm step13)) step14) step15) step16) step17) (Eq.symm step9)) (Eq.symm step10)) step7) step6) (Eq.symm step5))) (Eq.symm step27)
  have step30 : (op (op z w) (op x w)) = (op (op x w) (op (op z w) y)) := h (op z w) (op x w) y
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step24)) (Eq.symm step25)) step26) step27) step28) step29) (Eq.symm step30))
#print axioms c334_3839_prove
