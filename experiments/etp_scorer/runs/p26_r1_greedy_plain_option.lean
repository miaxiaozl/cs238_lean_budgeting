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

theorem c3605_3778_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3778 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op x (op (op y y) x)) := h x y x
  have step1 : (op (op x x) x) = (op x (op (op x x) x)) := h (op x x) x x
  have step2 : (op (op x y) x) = (op x (op (op x x) x)) := h (op x y) x x
  have step3 : (op y y) = (op x (op (op y y) x)) := h y y x
  have step4 : (op (op x y) x) = (op (op y y) x) := congr (congrArg op (Eq.trans step0 (Eq.symm step3))) rfl
  have step5 : (op x (op (op x x) x)) = (op x (op (op y y) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step1 (Eq.symm step2)) step4)
  have step6 : (op x (op x y)) = (op x (op (op y y) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step5)) (Eq.symm step2)) step4)
  have step7 : (op x (op x y)) = (op x (op (op (op x y) (op x y)) x)) := h x (op x y) x
  have step8 : (op (op (op y z) (op z z)) (op x y)) = (op x (op (op (op x y) (op x y)) x)) := h (op (op y z) (op z z)) (op x y) x
  have step9 : (op (op (op y z) (op z z)) (op x y)) = (op (op z z) (op (op (op x y) (op x y)) (op z z))) := h (op (op y z) (op z z)) (op x y) (op z z)
  have step10 : (op y z) = (op x (op (op z z) x)) := h y z x
  have step11 : (op z z) = (op x (op (op z z) x)) := h z z x
  have step12 : (op (op z z) (op z z)) = (op (op y z) (op z z)) := congr (congrArg op (Eq.trans step11 (Eq.symm step10))) rfl
  have step13 : (op (op y z) (op z z)) = (op x (op (op (op z z) (op z z)) x)) := h (op y z) (op z z) x
  have step14 : (op (op (op y z) (op z z)) (op z z)) = (op x (op (op (op z z) (op z z)) x)) := h (op (op y z) (op z z)) (op z z) x
  have step15 : (op (op (op y z) (op z z)) (op z z)) = (op (op (op y z) (op z z)) (op y z)) := congr (congrArg op rfl) (Eq.trans step11 (Eq.symm step10))
  have step16 : (op (op (op y z) (op z z)) (op y z)) = (op (op x y) (op (op (op y z) (op y z)) (op x y))) := h (op (op y z) (op z z)) (op y z) (op x y)
  have step17 : (op x x) = (op x (op (op x x) x)) := h x x x
  have step18 : (op (op y z) (op y z)) = (op (op y z) (op z z)) := congr (congrArg op rfl) (Eq.trans step10 (Eq.symm step11))
  have step19 : (op (op (op y z) (op y z)) (op x y)) = (op (op (op y z) (op z z)) (op x y)) := congr (congrArg op step18) rfl
  have step20 : (op (op x y) (op (op (op y z) (op y z)) (op x y))) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans step0 (Eq.symm step5)) (Eq.symm step17))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step19 step8) (Eq.symm step7)) step6) (Eq.symm step5)) (Eq.symm step17))
  have step21 : (op (op x y) (op x y)) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans (Eq.trans step0 (Eq.symm step5)) (Eq.symm step17))) (Eq.trans (Eq.trans step0 (Eq.symm step5)) (Eq.symm step17))
  have step22 : (op (op (op z z) (op z z)) (op y z)) = (op (op (op x y) (op x y)) (op y z)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step12 step13) (Eq.symm step14)) step15) step16) step20) (Eq.symm step21))) rfl
  have step23 : (op (op (op x y) (op x y)) (op z z)) = (op (op (op x y) (op x y)) (op y z)) := congr (congrArg op rfl) (Eq.trans step11 (Eq.symm step10))
  have step24 : (op (op y z) (op (op (op z z) (op z z)) (op y z))) = (op (op z z) (op (op (op x y) (op x y)) (op z z))) := congr (congrArg op (Eq.trans step10 (Eq.symm step11))) (Eq.trans step22 (Eq.symm step23))
  have step25 : (op (op (op y z) (op z z)) (op z z)) = (op (op y z) (op (op (op z z) (op z z)) (op y z))) := h (op (op y z) (op z z)) (op z z) (op y z)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step6)) step7) (Eq.symm step8)) step9) (Eq.symm step24)) (Eq.symm step25)) step14) (Eq.symm step13))
#print axioms c3605_3778_prove

theorem c3605_4034_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4034 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op w (op (op y y) w)) := h x y w
  have step1 : (op (op (op z (op z w)) x) y) = (op w (op (op y y) w)) := h (op (op z (op z w)) x) y w
  have step2 : (op (op (op z (op z w)) x) y) = (op (op x y) (op (op y y) (op x y))) := h (op (op z (op z w)) x) y (op x y)
  have step3 : (op y y) = (op w (op (op y y) w)) := h y y w
  have step4 : (op (op y y) (op x y)) = (op (op x y) (op x y)) := congr (congrArg op (Eq.trans step3 (Eq.symm step0))) rfl
  have step5 : (op (op x y) (op x y)) = (op (op (op z (op z w)) x) (op (op (op x y) (op x y)) (op (op z (op z w)) x))) := h (op x y) (op x y) (op (op z (op z w)) x)
  have step6 : (op (op (op z (op z w)) x) (op x y)) = (op (op (op z (op z w)) x) (op (op (op x y) (op x y)) (op (op z (op z w)) x))) := h (op (op z (op z w)) x) (op x y) (op (op z (op z w)) x)
  have step7 : (op (op z (op z w)) x) = (op x (op (op x x) x)) := h (op z (op z w)) x x
  have step8 : (op w w) = (op w (op (op w w) w)) := h w w w
  have step9 : (op (op w w) w) = (op w (op (op w w) w)) := h (op w w) w w
  have step10 : (op (op x x) w) = (op w (op (op w w) w)) := h (op x x) w w
  have step11 : (op w (op (op w w) w)) = (op w (op (op x x) w)) := congr (congrArg op rfl) (Eq.trans step9 (Eq.symm step10))
  have step12 : (op (op x x) x) = (op w (op (op x x) w)) := h (op x x) x w
  have step13 : (op x (op w w)) = (op x (op (op x x) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step8 step11) (Eq.symm step12))
  have step14 : (op x (op w w)) = (op w (op (op (op w w) (op w w)) w)) := h x (op w w) w
  have step15 : (op w (op w w)) = (op w (op (op (op w w) (op w w)) w)) := h w (op w w) w
  have step16 : (op x w) = (op w (op (op w w) w)) := h x w w
  have step17 : (op w (op x w)) = (op w (op w w)) := congr (congrArg op rfl) (Eq.trans step16 (Eq.symm step8))
  have step18 : (op w (op x w)) = (op w (op (op (op x w) (op x w)) w)) := h w (op x w) w
  have step19 : (op (op z (op z w)) x) = (op w (op (op x x) w)) := h (op z (op z w)) x w
  have step20 : (op (op (op z (op z w)) x) (op (op z (op z w)) x)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans (Eq.trans step19 (Eq.symm step11)) (Eq.symm step8))) (Eq.trans (Eq.trans step19 (Eq.symm step11)) (Eq.symm step8))
  have step21 : (op w x) = (op w (op (op x x) w)) := h w x w
  have step22 : (op (op w x) (op w x)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans (Eq.trans step21 (Eq.symm step11)) (Eq.symm step8))) (Eq.trans (Eq.trans step21 (Eq.symm step11)) (Eq.symm step8))
  have step23 : (op (op (op (op z (op z w)) x) (op (op z (op z w)) x)) w) = (op (op (op w x) (op w x)) w) := congr (congrArg op (Eq.trans step20 (Eq.symm step22))) rfl
  have step24 : (op (op x w) (op x w)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans step16 (Eq.symm step8))) (Eq.trans step16 (Eq.symm step8))
  have step25 : (op (op (op x w) (op x w)) w) = (op (op (op w x) (op w x)) w) := congr (congrArg op (Eq.trans step24 (Eq.symm step22))) rfl
  have step26 : (op w (op (op (op (op z (op z w)) x) (op (op z (op z w)) x)) w)) = (op w (op (op (op x w) (op x w)) w)) := congr (congrArg op rfl) (Eq.trans step23 (Eq.symm step25))
  have step27 : (op (op (op z (op z w)) x) (op (op z (op z w)) x)) = (op w (op (op (op (op z (op z w)) x) (op (op z (op z w)) x)) w)) := h (op (op z (op z w)) x) (op (op z (op z w)) x) w
  have step28 : (op (op (op z (op z w)) x) (op x y)) = (op (op (op (op z (op z w)) x) (op (op z (op z w)) x)) (op x y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step7 (Eq.symm step13)) step14) (Eq.symm step15)) (Eq.symm step17)) step18) (Eq.symm step26)) (Eq.symm step27))) rfl
  have step29 : (op z w) = (op w (op (op w w) w)) := h z w w
  have step30 : (op (op w w) (op w w)) = (op (op z w) (op z w)) := congr (congrArg op (Eq.trans step8 (Eq.symm step29))) (Eq.trans step8 (Eq.symm step29))
  have step31 : (op (op (op z w) (op z w)) (op x y)) = (op (op (op (op z (op z w)) x) (op (op z (op z w)) x)) (op x y)) := congr (congrArg op (Eq.trans (Eq.symm step30) (Eq.symm step20))) rfl
  have step32 : (op (op x y) (op (op y y) (op x y))) = (op (op x y) (op (op (op z w) (op z w)) (op x y))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step4 step5) (Eq.symm step6)) step28) (Eq.symm step31))
  have step33 : (op (op (op z (op z w)) x) (op z w)) = (op (op x y) (op (op (op z w) (op z w)) (op x y))) := h (op (op z (op z w)) x) (op z w) (op x y)
  have step34 : (op (op (op z (op z w)) x) (op z w)) = (op w (op (op (op z w) (op z w)) w)) := h (op (op z (op z w)) x) (op z w) w
  have step35 : (op x x) = (op w (op (op x x) w)) := h x x w
  have step36 : (op (op (op z w) (op z w)) w) = (op (op x x) w) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step30) (Eq.symm step20)) step27) step26) (Eq.symm step18)) step17) step15) (Eq.symm step14)) step13) (Eq.symm step7)) step19) (Eq.symm step35))) rfl
  have step37 : (op w (op (op (op z w) (op z w)) w)) = (op w (op (op x x) w)) := congr (congrArg op rfl) step36
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step1)) step2) step32) (Eq.symm step33)) step34) step37) (Eq.symm step19))
#print axioms c3605_4034_prove

theorem c3605_3584_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3584 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v0)) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 (op v3 v3) v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived7 z (op x x) x y))
#print axioms c3605_3584_prove

theorem c3605_3622_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3622 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v0)) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 (op v3 v3) v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived7 z (op z y) x y))
#print axioms c3605_3622_prove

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

theorem c3605_4523_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4523 A op) := by
  intro A op h x y z
  have step0 : (op x (op y z)) = (op x (op (op (op y z) (op y z)) x)) := h x (op y z) x
  have step1 : (op (op x (op y z)) (op y z)) = (op x (op (op (op y z) (op y z)) x)) := h (op x (op y z)) (op y z) x
  have step2 : (op (op x (op y z)) (op y z)) = (op (op (op y x) x) (op (op (op y z) (op y z)) (op (op y x) x))) := h (op x (op y z)) (op y z) (op (op y x) x)
  have step3 : (op (op y x) x) = (op x (op (op x x) x)) := h (op y x) x x
  have step4 : (op x x) = (op x (op (op x x) x)) := h x x x
  have step5 : (op (op y z) (op y z)) = (op (op x (op y z)) (op (op (op y z) (op y z)) (op x (op y z)))) := h (op y z) (op y z) (op x (op y z))
  have step6 : (op (op x (op y z)) (op y z)) = (op (op x (op y z)) (op (op (op y z) (op y z)) (op x (op y z)))) := h (op x (op y z)) (op y z) (op x (op y z))
  have step7 : (op (op (op y z) (op y z)) (op (op y x) x)) = (op (op x (op y z)) (op (op y x) x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step5 (Eq.symm step6)) step1) (Eq.symm step0))) rfl
  have step8 : (op (op x (op y z)) (op (op y x) x)) = (op x (op (op (op (op y x) x) (op (op y x) x)) x)) := h (op x (op y z)) (op (op y x) x) x
  have step9 : (op (op (op y x) x) (op (op y x) x)) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans step3 (Eq.symm step4))) (Eq.trans step3 (Eq.symm step4))
  have step10 : (op (op (op (op y x) x) (op (op y x) x)) x) = (op (op (op x x) (op x x)) x) := congr (congrArg op step9) rfl
  have step11 : (op x (op (op (op (op y x) x) (op (op y x) x)) x)) = (op x (op (op (op x x) (op x x)) x)) := congr (congrArg op rfl) step10
  have step12 : (op y (op x x)) = (op x (op (op (op x x) (op x x)) x)) := h y (op x x) x
  have step13 : (op (op y y) x) = (op x (op (op x x) x)) := h (op y y) x x
  have step14 : (op y x) = (op x (op (op x x) x)) := h y x x
  have step15 : (op (op x x) x) = (op (op y x) x) := congr (congrArg op (Eq.trans step4 (Eq.symm step14))) rfl
  have step16 : (op x (op (op y y) x)) = (op x (op (op x x) x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step13 (Eq.symm step3)) (Eq.symm step15))
  have step17 : (op (op x x) y) = (op x (op (op y y) x)) := h (op x x) y x
  have step18 : (op y (op x x)) = (op y (op (op x x) y)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step4 (Eq.symm step16)) (Eq.symm step17))
  have step19 : (op (op y x) x) = (op y (op (op x x) y)) := h (op y x) x y
  have step20 : (op (op (op y x) x) (op (op (op y z) (op y z)) (op (op y x) x))) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans step3 (Eq.symm step4))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step7 step8) step11) (Eq.symm step12)) step18) (Eq.symm step19)) step3) (Eq.symm step4))
  have step21 : (op (op (op y x) x) (op (op y x) x)) = (op (op x (op y z)) (op (op (op (op y x) x) (op (op y x) x)) (op x (op y z)))) := h (op (op y x) x) (op (op y x) x) (op x (op y z))
  have step22 : (op (op x (op y z)) (op (op y x) x)) = (op (op x (op y z)) (op (op (op (op y x) x) (op (op y x) x)) (op x (op y z)))) := h (op x (op y z)) (op (op y x) x) (op x (op y z))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step1)) step2) step20) (Eq.symm step9)) step21) (Eq.symm step22)) step8) step11) (Eq.symm step12)) step18) (Eq.symm step19))
#print axioms c3605_4523_prove
