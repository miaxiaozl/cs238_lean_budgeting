import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L49 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op y x)))
def L3255 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x (op y x)))
def L3308 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op x (op y x)))
def L3390 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x (op z w)))
def L3402 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op y z)))
def L3444 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op z u)))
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

theorem c3402_3308_prove : (∀ (A : Type) (op : A → A → A), L3402 A op → L3308 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived11 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v0))) = (op v3 v2) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 v2 (op v2 v0) v1))) (Eq.symm (h v3 v2 v0)))
  exact (Eq.symm (derived11 x x y x))
#print axioms c3402_3308_prove

theorem c3255_3390_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3255 A op → L3390 A op) := by
  intro claim
  exact (by unfold L3390; decide : ¬ L3390 Bool m2) (claim Bool m2 (by unfold L3255; decide))
#print axioms c3255_3390_disprove

theorem c3402_3390_prove : (∀ (A : Type) (op : A → A → A), L3402 A op → L3390 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op w (op y (op y w))) := h x y w
  have step1 : (op y w) = (op w (op w (op w w))) := h y w w
  have step2 : (op w w) = (op w (op w (op w w))) := h w w w
  have step3 : (op w w) = (op (op w w) (op w (op w (op w w)))) := h w w (op w w)
  have step4 : (op (op w w) w) = (op w (op w (op w w))) := h (op w w) w w
  have step5 : (op (op w w) (op w (op w (op w w)))) = (op (op w w) (op (op w w) w)) := congr (congrArg op rfl) (Eq.symm step4)
  have step6 : (op z w) = (op w (op w (op w w))) := h z w w
  have step7 : (op (op w w) w) = (op (op z w) w) := congr (congrArg op (Eq.trans step2 (Eq.symm step6))) rfl
  have step8 : (op (op w w) (op (op w w) w)) = (op (op z w) (op (op z w) w)) := congr (congrArg op (Eq.trans step2 (Eq.symm step6))) step7
  have step9 : (op (op x y) (op z w)) = (op (op z (op x (op z w))) (op (op z w) (op (op z w) (op z (op x (op z w)))))) := h (op x y) (op z w) (op z (op x (op z w)))
  have step10 : (op (op x (op z w)) (op z w)) = (op (op z (op x (op z w))) (op (op z w) (op (op z w) (op z (op x (op z w)))))) := h (op x (op z w)) (op z w) (op z (op x (op z w)))
  have step11 : (op (op z (op x (op z w))) w) = (op w (op w (op w w))) := h (op z (op x (op z w))) w w
  have step12 : (op (op z (op x (op z w))) w) = (op (op z (op x (op z w))) (op w (op w (op z (op x (op z w)))))) := h (op z (op x (op z w))) w (op z (op x (op z w)))
  have step13 : (op (op x (op z w)) w) = (op (op z (op x (op z w))) (op w (op w (op z (op x (op z w)))))) := h (op x (op z w)) w (op z (op x (op z w)))
  have step14 : (op (op x (op z w)) (op z w)) = (op (op x (op z w)) (op (op x (op z w)) w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step6 (Eq.symm step11)) step12) (Eq.symm step13))
  have step15 : (op (op x (op z w)) (op x (op z w))) = (op (op z (op x (op z w))) (op (op x (op z w)) (op (op x (op z w)) (op z (op x (op z w)))))) := h (op x (op z w)) (op x (op z w)) (op z (op x (op z w)))
  have step16 : (op (op z (op x (op z w))) (op x (op z w))) = (op (op z (op x (op z w))) (op (op x (op z w)) (op (op x (op z w)) (op z (op x (op z w)))))) := h (op z (op x (op z w))) (op x (op z w)) (op z (op x (op z w)))
  have step17 : (op (op z (op x (op z w))) (op x (op z w))) = (op w (op (op x (op z w)) (op (op x (op z w)) w))) := h (op z (op x (op z w))) (op x (op z w)) w
  have step18 : (op z (op x (op z w))) = (op w (op (op x (op z w)) (op (op x (op z w)) w))) := h z (op x (op z w)) w
  have step19 : (op (op x (op z w)) (op (op x (op z w)) (op x (op z w)))) = (op (op x (op z w)) (op z (op x (op z w)))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step15 (Eq.symm step16)) step17) (Eq.symm step18))
  have step20 : (op (op x (op z w)) (op z (op x (op z w)))) = (op (op z (op x (op z w))) (op (op z (op x (op z w))) (op (op z (op x (op z w))) (op z (op x (op z w)))))) := h (op x (op z w)) (op z (op x (op z w))) (op z (op x (op z w)))
  have step21 : (op (op z (op x (op z w))) (op z (op x (op z w)))) = (op (op z (op x (op z w))) (op (op z (op x (op z w))) (op (op z (op x (op z w))) (op z (op x (op z w)))))) := h (op z (op x (op z w))) (op z (op x (op z w))) (op z (op x (op z w)))
  have step22 : (op (op z (op x (op z w))) (op z (op x (op z w)))) = (op w (op (op z (op x (op z w))) (op (op z (op x (op z w))) w))) := h (op z (op x (op z w))) (op z (op x (op z w))) w
  have step23 : (op (op z (op x (op z w))) (op (op z (op x (op z w))) w)) = (op (op z (op x (op z w))) (op z w)) := congr (congrArg op rfl) (Eq.trans step11 (Eq.symm step6))
  have step24 : (op (op z (op x (op z w))) (op z w)) = (op w (op (op z w) (op (op z w) w))) := h (op z (op x (op z w))) (op z w) w
  have step25 : (op x (op z w)) = (op w (op (op z w) (op (op z w) w))) := h x (op z w) w
  have step26 : (op x w) = (op w (op w (op w w))) := h x w w
  have step27 : (op x (op x w)) = (op x (op z w)) := congr (congrArg op rfl) (Eq.trans step26 (Eq.symm step6))
  have step28 : (op x (op x w)) = (op w (op (op x w) (op (op x w) w))) := h x (op x w) w
  have step29 : (op w (op x w)) = (op w (op (op x w) (op (op x w) w))) := h w (op x w) w
  have step30 : (op w (op x w)) = (op w (op w w)) := congr (congrArg op rfl) (Eq.trans step26 (Eq.symm step2))
  have step31 : (op w (op (op z (op x (op z w))) (op (op z (op x (op z w))) w))) = (op w (op w (op w w))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step23 step24) (Eq.symm step25)) (Eq.symm step27)) step28) (Eq.symm step29)) step30)
  have step32 : (op (op x (op z w)) (op (op x (op z w)) (op (op x (op z w)) (op x (op z w))))) = (op (op x (op z w)) (op (op x (op z w)) w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step19 step20) (Eq.symm step21)) step22) step31) (Eq.symm step11)) step12) (Eq.symm step13))
  have step33 : (op (op z (op x (op z w))) (op x (op z w))) = (op (op x (op z w)) (op (op x (op z w)) (op (op x (op z w)) (op x (op z w))))) := h (op z (op x (op z w))) (op x (op z w)) (op x (op z w))
  have step34 : (op (op x y) (op x (op z w))) = (op (op z (op x (op z w))) (op (op x (op z w)) (op (op x (op z w)) (op z (op x (op z w)))))) := h (op x y) (op x (op z w)) (op z (op x (op z w)))
  have step35 : (op (op z (op x (op z w))) (op z w)) = (op (op z (op x (op z w))) (op (op z w) (op (op z w) (op z (op x (op z w)))))) := h (op z (op x (op z w))) (op z w) (op z (op x (op z w)))
  have step36 : (op (op x y) (op x (op z w))) = (op (op x y) (op z (op x (op z w)))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step25 (Eq.symm step24)) step35) (Eq.symm step10)) step14) (Eq.symm step32)) (Eq.symm step33)) step17) (Eq.symm step18))
  have step37 : (op (op x y) (op (op x y) (op z w))) = (op (op x y) (op (op x y) (op z (op x (op z w))))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step9 (Eq.symm step10)) step14) (Eq.symm step32)) (Eq.symm step33)) step16) (Eq.symm step34)) step36)
  have step38 : (op (op x y) (op z (op x (op z w)))) = (op (op z (op x (op z w))) (op (op z (op x (op z w))) (op (op z (op x (op z w))) (op z (op x (op z w)))))) := h (op x y) (op z (op x (op z w))) (op z (op x (op z w)))
  have step39 : (op (op x y) (op z w)) = (op (op x y) (op (op x y) (op z (op x (op z w))))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step6 (Eq.symm step31)) (Eq.symm step22)) step21) (Eq.symm step38))
  have step40 : (op (op z w) (op (op x y) (op (op x y) (op z w)))) = (op (op z w) (op (op z w) w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step37 (Eq.symm step39)) step9) (Eq.symm step10)) step14) (Eq.symm step32)) (Eq.symm step33)) step16) (Eq.symm step34)) step36) step38) (Eq.symm step21)) step22) step31) (Eq.symm step4)) step7)
  have step41 : (op (op z (op x (op z w))) (op x y)) = (op (op z w) (op (op x y) (op (op x y) (op z w)))) := h (op z (op x (op z w))) (op x y) (op z w)
  have step42 : (op (op z (op x (op z w))) (op x y)) = (op (op z (op x (op z w))) (op (op x y) (op (op x y) (op z (op x (op z w)))))) := h (op z (op x (op z w))) (op x y) (op z (op x (op z w)))
  have step43 : (op (op x (op z w)) (op x y)) = (op (op z (op x (op z w))) (op (op x y) (op (op x y) (op z (op x (op z w)))))) := h (op x (op z w)) (op x y) (op z (op x (op z w)))
  have step44 : (op (op z (op x (op z w))) y) = (op w (op y (op y w))) := h (op z (op x (op z w))) y w
  have step45 : (op (op z (op x (op z w))) y) = (op (op z (op x (op z w))) (op y (op y (op z (op x (op z w)))))) := h (op z (op x (op z w))) y (op z (op x (op z w)))
  have step46 : (op (op x (op z w)) y) = (op (op z (op x (op z w))) (op y (op y (op z (op x (op z w)))))) := h (op x (op z w)) y (op z (op x (op z w)))
  have step47 : (op (op x (op z w)) (op x y)) = (op (op x (op z w)) (op (op x (op z w)) y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step44)) step45) (Eq.symm step46))
  have step48 : (op y (op y w)) = (op y (op (op x (op z w)) (op (op x (op z w)) y))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 (Eq.symm step2)) step3) step5) step8) (Eq.symm step40)) (Eq.symm step41)) step42) (Eq.symm step43)) step47)
  have step49 : (op z (op x (op z w))) = (op y (op (op x (op z w)) (op (op x (op z w)) y))) := h z (op x (op z w)) y
  have step50 : (op w (op y (op y w))) = (op w (op (op x (op z w)) (op (op x (op z w)) w))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step48 (Eq.symm step49)) step18) (Eq.symm step17)) step33) step32)
  exact (Eq.trans (Eq.trans step0 step50) (Eq.symm step18))
#print axioms c3402_3390_prove

theorem c3255_3308_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3255 A op → L3308 A op) := by
  intro claim
  exact (by unfold L3308; decide : ¬ L3308 Bool m2) (claim Bool m2 (by unfold L3255; decide))
#print axioms c3255_3308_disprove

theorem c3402_3444_prove : (∀ (A : Type) (op : A → A → A), L3402 A op → L3444 A op) := by
  intro A op h u w x y z
  have step0 : (op x y) = (op u (op y (op y u))) := h x y u
  have step1 : (op u y) = (op u (op y (op y u))) := h u y u
  have step2 : (op u (op x y)) = (op u (op u y)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step1))
  have step3 : (op u (op x y)) = (op (op z (op w (op z u))) (op (op x y) (op (op x y) (op z (op w (op z u)))))) := h u (op x y) (op z (op w (op z u)))
  have step4 : (op z (op w (op z u))) = (op u (op (op w (op z u)) (op (op w (op z u)) u))) := h z (op w (op z u)) u
  have step5 : (op (op z (op w (op z u))) (op w (op z u))) = (op u (op (op w (op z u)) (op (op w (op z u)) u))) := h (op z (op w (op z u))) (op w (op z u)) u
  have step6 : (op (op z (op w (op z u))) (op w (op z u))) = (op (op z u) (op (op w (op z u)) (op (op w (op z u)) (op z u)))) := h (op z (op w (op z u))) (op w (op z u)) (op z u)
  have step7 : (op (op w (op z u)) (op z u)) = (op (op z (op w (op z u))) (op (op z u) (op (op z u) (op z (op w (op z u)))))) := h (op w (op z u)) (op z u) (op z (op w (op z u)))
  have step8 : (op (op z (op w (op z u))) (op z u)) = (op (op z (op w (op z u))) (op (op z u) (op (op z u) (op z (op w (op z u)))))) := h (op z (op w (op z u))) (op z u) (op z (op w (op z u)))
  have step9 : (op (op z (op w (op z u))) (op z u)) = (op u (op (op z u) (op (op z u) u))) := h (op z (op w (op z u))) (op z u) u
  have step10 : (op w (op z u)) = (op u (op (op z u) (op (op z u) u))) := h w (op z u) u
  have step11 : (op (op w (op z u)) (op (op w (op z u)) (op z u))) = (op (op w (op z u)) (op w (op z u))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step7 (Eq.symm step8)) step9) (Eq.symm step10))
  have step12 : (op (op w (op z u)) (op w (op z u))) = (op (op z (op w (op z u))) (op (op w (op z u)) (op (op w (op z u)) (op z (op w (op z u)))))) := h (op w (op z u)) (op w (op z u)) (op z (op w (op z u)))
  have step13 : (op (op z (op w (op z u))) (op w (op z u))) = (op (op z (op w (op z u))) (op (op w (op z u)) (op (op w (op z u)) (op z (op w (op z u)))))) := h (op z (op w (op z u))) (op w (op z u)) (op z (op w (op z u)))
  have step14 : (op (op z (op w (op z u))) (op (op z (op w (op z u))) (op z u))) = (op (op z (op w (op z u))) (op w (op z u))) := congr (congrArg op rfl) (Eq.trans step9 (Eq.symm step10))
  have step15 : (op (op z u) (op (op w (op z u)) (op (op w (op z u)) (op z u)))) = (op (op z u) (op (op z (op w (op z u))) (op (op z (op w (op z u))) (op z u)))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step11 step12) (Eq.symm step13)) (Eq.symm step14))
  have step16 : (op (op z (op w (op z u))) (op z (op w (op z u)))) = (op (op z u) (op (op z (op w (op z u))) (op (op z (op w (op z u))) (op z u)))) := h (op z (op w (op z u))) (op z (op w (op z u))) (op z u)
  have step17 : (op (op z (op w (op z u))) (op z (op w (op z u)))) = (op u (op (op z (op w (op z u))) (op (op z (op w (op z u))) u))) := h (op z (op w (op z u))) (op z (op w (op z u))) u
  have step18 : (op (op z (op w (op z u))) u) = (op u (op u (op u u))) := h (op z (op w (op z u))) u u
  have step19 : (op z u) = (op u (op u (op u u))) := h z u u
  have step20 : (op (op z (op w (op z u))) (op (op z (op w (op z u))) u)) = (op (op z (op w (op z u))) (op z u)) := congr (congrArg op rfl) (Eq.trans step18 (Eq.symm step19))
  have step21 : (op w u) = (op u (op u (op u u))) := h w u u
  have step22 : (op w (op w u)) = (op w (op z u)) := congr (congrArg op rfl) (Eq.trans step21 (Eq.symm step19))
  have step23 : (op u (op (op z (op w (op z u))) (op (op z (op w (op z u))) u))) = (op u (op w (op w u))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step20 step9) (Eq.symm step10)) (Eq.symm step22))
  have step24 : (op (op z (op w (op z u))) w) = (op u (op w (op w u))) := h (op z (op w (op z u))) w u
  have step25 : (op (op z (op w (op z u))) w) = (op (op w (op z u)) (op w (op w (op w (op z u))))) := h (op z (op w (op z u))) w (op w (op z u))
  have step26 : (op (op z (op w (op z u))) (op z u)) = (op (op z u) (op (op z u) (op (op z u) (op z u)))) := h (op z (op w (op z u))) (op z u) (op z u)
  have step27 : (op u u) = (op u (op u (op u u))) := h u u u
  have step28 : (op (op u u) u) = (op u (op u (op u u))) := h (op u u) u u
  have step29 : (op (op z u) (op z u)) = (op (op u u) (op (op u u) u)) := congr (congrArg op (Eq.trans step19 (Eq.symm step27))) (Eq.trans step19 (Eq.symm step28))
  have step30 : (op (op u u) (op u (op u (op u u)))) = (op (op u u) (op (op u u) u)) := congr (congrArg op rfl) (Eq.symm step28)
  have step31 : (op u u) = (op (op u u) (op u (op u (op u u)))) := h u u (op u u)
  have step32 : (op (op z u) (op (op z u) (op z u))) = (op (op u u) (op (op u u) u)) := congr (congrArg op (Eq.trans step19 (Eq.symm step27))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step29 (Eq.symm step30)) (Eq.symm step31)) step27) (Eq.symm step28))
  have step33 : (op (op z u) (op (op z u) (op (op z u) (op z u)))) = (op (op u u) (op (op u u) u)) := congr (congrArg op (Eq.trans step19 (Eq.symm step27))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step32 (Eq.symm step30)) (Eq.symm step31)) step27) (Eq.symm step28))
  have step34 : (op w (op w (op z u))) = (op w (op z u)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step10 (Eq.symm step9)) step26) step33) (Eq.symm step30)) (Eq.symm step31)) step27) (Eq.symm step19))
  have step35 : (op w (op w (op w (op z u)))) = (op w (op z u)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step34 step10) (Eq.symm step9)) step26) step33) (Eq.symm step30)) (Eq.symm step31)) step27) (Eq.symm step19))
  have step36 : (op (op w (op z u)) (op w (op w (op w (op z u))))) = (op (op u u) (op (op u u) u)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step10 (Eq.symm step9)) step26) step33) (Eq.symm step30)) (Eq.symm step31))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step35 step10) (Eq.symm step9)) step26) step33) (Eq.symm step30)) (Eq.symm step31)) step27) (Eq.symm step28))
  have step37 : (op (op x y) (op z (op w (op z u)))) = (op (op z (op w (op z u))) (op (op z (op w (op z u))) (op (op z (op w (op z u))) (op z (op w (op z u)))))) := h (op x y) (op z (op w (op z u))) (op z (op w (op z u)))
  have step38 : (op (op z (op w (op z u))) (op z (op w (op z u)))) = (op (op z (op w (op z u))) (op (op z (op w (op z u))) (op (op z (op w (op z u))) (op z (op w (op z u)))))) := h (op z (op w (op z u))) (op z (op w (op z u))) (op z (op w (op z u)))
  have step39 : (op (op x y) (op (op x y) (op z (op w (op z u))))) = (op (op x y) (op z (op w (op z u)))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step37 (Eq.symm step38)) step16) (Eq.symm step15)) (Eq.symm step6)) step5) (Eq.symm step4))
  have step40 : (op (op u u) u) = (op (op z u) u) := congr (congrArg op (Eq.trans step27 (Eq.symm step19))) rfl
  have step41 : (op (op z u) u) = (op (op w (op z u)) u) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step19 (Eq.symm step27)) step31) step30) (Eq.symm step33)) (Eq.symm step26)) step9) (Eq.symm step10))) rfl
  have step42 : (op (op z (op w (op z u))) (op (op x y) (op (op x y) (op z (op w (op z u)))))) = (op (op w (op z u)) (op (op w (op z u)) u)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step4 (Eq.symm step5)) step6) step15) (Eq.symm step16)) step17) step23) (Eq.symm step24)) step25) step36) (Eq.symm step33)) (Eq.symm step26)) step9) (Eq.symm step10))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step39 step37) (Eq.symm step38)) step17) step23) (Eq.symm step24)) step25) step36) (Eq.symm step30)) (Eq.symm step31)) step27) (Eq.symm step28)) step40) step41)
  have step43 : (op (op z u) (op (op z u) u)) = (op (op w (op z u)) (op (op w (op z u)) u)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step19 (Eq.symm step27)) step31) step30) (Eq.symm step33)) (Eq.symm step26)) step9) (Eq.symm step10))) step41
  have step44 : (op (op u u) (op (op u u) u)) = (op (op z u) (op (op z u) u)) := congr (congrArg op (Eq.trans step27 (Eq.symm step19))) step40
  have step45 : (op y u) = (op u (op u (op u u))) := h y u u
  have step46 : (op y (op u (op u y))) = (op y (op y u)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step2) step3) step42) (Eq.symm step43)) (Eq.symm step44)) (Eq.symm step30)) (Eq.symm step31)) step27) (Eq.symm step45))
  have step47 : (op z u) = (op y (op u (op u y))) := h z u y
  have step48 : (op u (op y (op y u))) = (op u (op (op w (op z u)) (op (op w (op z u)) u))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step46) (Eq.symm step47)) step19) (Eq.symm step27)) step31) step30) step44) step43)
  exact (Eq.trans (Eq.trans step0 step48) (Eq.symm step4))
#print axioms c3402_3444_prove

theorem c7_3390_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3390 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3390_prove

theorem c7_3308_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3308 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3308_prove

theorem c7_3444_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3444 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3444_prove

theorem c3255_3444_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3255 A op → L3444 A op) := by
  intro claim
  exact (by unfold L3444; decide : ¬ L3444 Bool m2) (claim Bool m2 (by unfold L3255; decide))
#print axioms c3255_3444_disprove
