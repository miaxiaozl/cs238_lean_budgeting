import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L390 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) x)
def L394 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) x)
def L402 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z z) x)
def L3881 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y (op x y)) y)
def L3925 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op y x)) y)
def L4080 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op y x) x) x)
def L4174 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) x) x)
def L4191 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) x) x)
def L4199 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) z) x)
def L4208 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) x) x)
def L4225 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z z) x) x)
def L4610 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op y z) x)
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

theorem c390_4199_prove : (∀ (A : Type) (op : A → A → A), L390 A op → L4199 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op y x) x) := h x y x
  have step1 : (op y x) = (op (op x x) y) := h y x x
  have step2 : (op (op (op x x) y) x) = (op (op y x) x) := congr (congrArg op (Eq.symm step1)) rfl
  have step3 : (op x (op x x)) = (op (op (op x x) y) x) := h x (op x x) y
  have step4 : (op x (op x x)) = (op (op (op x x) x) x) := h x (op x x) x
  have step5 : (op x x) = (op (op x x) x) := h x x x
  have step6 : (op (op (op x x) x) x) = (op (op x x) x) := congr (congrArg op (Eq.symm step5)) rfl
  have step7 : (op x x) = (op (op x z) x) := h x x z
  have step8 : (op z z) = (op (op z x) z) := h z z x
  have step9 : (op (op z z) x) = (op (op (op z x) z) x) := congr (congrArg op step8) rfl
  have step10 : (op x z) = (op (op z z) x) := h x z z
  have step11 : (op (op (op (op z x) z) x) x) = (op (op x z) x) := congr (congrArg op (Eq.trans (Eq.symm step9) (Eq.symm step10))) rfl
  have step12 : (op (op (op (op z x) z) x) x) = (op (op x y) (op (op (op z x) z) x)) := h (op (op (op z x) z) x) x y
  have step13 : (op (op x y) x) = (op (op x y) (op x y)) := h (op x y) x y
  have step14 : (op x x) = (op (op x y) x) := h x x y
  have step15 : (op (op (op x y) (op x y)) (op (op (op z x) z) x)) = (op (op x y) (op (op (op z x) z) x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step13) (Eq.symm step14)) step5) (Eq.symm step6)) (Eq.symm step4)) step3) step2) (Eq.symm step0))) rfl
  have step16 : (op (op (op (op z x) z) x) (op x y)) = (op (op (op x y) (op x y)) (op (op (op z x) z) x)) := h (op (op (op z x) z) x) (op x y) (op x y)
  have step17 : (op (op (op (op z x) z) x) (op x y)) = (op (op (op x y) (op (op (op z x) z) x)) (op (op (op z x) z) x)) := h (op (op (op z x) z) x) (op x y) (op (op (op z x) z) x)
  have step18 : (op (op (op x y) (op (op (op z x) z) x)) (op (op (op z x) z) x)) = (op (op (op (op (op z x) z) x) x) (op (op (op z x) z) x)) := congr (congrArg op (Eq.symm step12)) rfl
  have step19 : (op (op (op (op z x) z) x) (op (op (op z x) z) x)) = (op (op (op (op (op z x) z) x) x) (op (op (op z x) z) x)) := h (op (op (op z x) z) x) (op (op (op z x) z) x) x
  have step20 : (op (op (op (op z x) z) x) (op (op z x) z)) = (op (op (op (op z x) z) x) (op (op (op z x) z) x)) := h (op (op (op z x) z) x) (op (op z x) z) x
  have step21 : (op (op (op (op z x) z) x) (op (op z x) z)) = (op (op x z) (op (op z x) z)) := congr (congrArg op (Eq.trans (Eq.symm step9) (Eq.symm step10))) rfl
  have step22 : (op (op (op z x) z) x) = (op (op x z) (op (op z x) z)) := h (op (op z x) z) x z
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step2)) (Eq.symm step3)) step4) step6) (Eq.symm step5)) step7) (Eq.symm step11)) step12) (Eq.symm step15)) (Eq.symm step16)) step17) step18) (Eq.symm step19)) (Eq.symm step20)) step21) (Eq.symm step22))
#print axioms c390_4199_prove

theorem c402_4199_prove : (∀ (A : Type) (op : A → A → A), L402 A op → L4199 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (derived1 v0 v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived6 (op z x) z x y))
#print axioms c402_4199_prove

theorem c394_3925_prove : (∀ (A : Type) (op : A → A → A), L394 A op → L3925 A op) := by
  intro A op h x y
  have step0 : (op x y) = (op (op x x) x) := h x y x
  have step1 : (op (op x x) x) = (op (op x (op x x)) (op x x)) := h (op x x) x x
  have step2 : (op x x) = (op (op x x) x) := h x x x
  have step3 : (op x (op y x)) = (op (op x x) x) := h x (op y x) x
  have step4 : (op x (op x x)) = (op x (op x (op y x))) := congr (congrArg op rfl) (Eq.trans step2 (Eq.symm step3))
  have step5 : (op (op x (op x x)) (op x x)) = (op (op x (op x (op y x))) (op x (op y x))) := congr (congrArg op step4) (Eq.trans step2 (Eq.symm step3))
  have step6 : (op (op x (op y x)) y) = (op (op x (op x (op y x))) (op x (op y x))) := h (op x (op y x)) y x
  exact (Eq.trans (Eq.trans (Eq.trans step0 step1) step5) (Eq.symm step6))
#print axioms c394_3925_prove

theorem c4225_394_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L394 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op (op x x) x) x) := h x y x
  have step1 : (op x x) = (op (op (op x x) x) x) := h x x x
  have step2 : (op x x) = (op (op (op (op x x) (op x x)) x) x) := h x x (op x x)
  have step3 : (op (op x y) (op x y)) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) (Eq.trans step0 (Eq.symm step1))
  have step4 : (op (op x y) (op x y)) = (op (op (op (op (op z x) x) (op (op z x) x)) (op x y)) (op x y)) := h (op x y) (op x y) (op (op z x) x)
  have step5 : (op (op x y) (op (op z x) x)) = (op (op (op (op (op z x) x) (op (op z x) x)) (op x y)) (op x y)) := h (op x y) (op (op z x) x) (op (op z x) x)
  have step6 : (op (op x y) (op (op z x) x)) = (op (op (op x x) (op x y)) (op x y)) := h (op x y) (op (op z x) x) x
  have step7 : (op (op x y) x) = (op (op (op x x) (op x y)) (op x y)) := h (op x y) x x
  have step8 : (op (op x y) x) = (op (op x x) x) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) rfl
  have step9 : (op (op (op x x) (op x x)) x) = (op (op (op x x) x) x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step3) step4) (Eq.symm step5)) step6) (Eq.symm step7)) step8)) rfl
  have step10 : (op (op (op (op x x) (op x x)) x) x) = (op (op x x) x) := congr (congrArg op (Eq.trans step9 (Eq.symm step1))) rfl
  have step11 : (op (op x y) (op z x)) = (op (op (op (op (op z x) x) (op (op z x) x)) (op x y)) (op x y)) := h (op x y) (op z x) (op (op z x) x)
  have step12 : (op (op x y) (op z x)) = (op (op x x) (op z x)) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) rfl
  have step13 : (op (op (op x x) (op z x)) (op z x)) = (op (op x x) (op z x)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step12) step11) (Eq.symm step5)) step6) (Eq.symm step7)) step8) (Eq.symm step10)) (Eq.symm step2))) rfl
  have step14 : (op (op z x) x) = (op (op (op x x) (op z x)) (op z x)) := h (op z x) x x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step1)) step2) step10) (Eq.symm step8)) step7) (Eq.symm step6)) step5) (Eq.symm step11)) step12) (Eq.symm step13)) (Eq.symm step14))
#print axioms c4225_394_prove

theorem c4225_3925_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L3925 A op) := fun A op h => c394_3925_prove A op (c4225_394_prove A op h)
#print axioms c4225_3925_prove

theorem c4225_4191_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L4191 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived10 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole v2) v2)) (derived1 v0 v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived10 z x x y))
#print axioms c4225_4191_prove

theorem c4225_4208_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L4208 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived10 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole v2) v2)) (derived1 v0 v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived10 z y x y))
#print axioms c4225_4208_prove

theorem c4225_4199_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L4199 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op (op x x) x) x) := h x y x
  have step1 : (op x x) = (op (op (op x x) x) x) := h x x x
  have step2 : (op x x) = (op (op (op (op x x) (op x x)) x) x) := h x x (op x x)
  have step3 : (op (op x y) (op x y)) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) (Eq.trans step0 (Eq.symm step1))
  have step4 : (op (op x y) (op x y)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op x y)) (op x y)) := h (op x y) (op x y) (op (op (op z x) z) x)
  have step5 : (op (op x y) (op (op (op z x) z) x)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op x y)) (op x y)) := h (op x y) (op (op (op z x) z) x) (op (op (op z x) z) x)
  have step6 : (op (op x y) (op (op (op z x) z) x)) = (op (op (op x x) (op x y)) (op x y)) := h (op x y) (op (op (op z x) z) x) x
  have step7 : (op (op x y) x) = (op (op (op x x) (op x y)) (op x y)) := h (op x y) x x
  have step8 : (op (op x y) x) = (op (op x x) x) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) rfl
  have step9 : (op (op (op x x) (op x x)) x) = (op (op (op x x) x) x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step3) step4) (Eq.symm step5)) step6) (Eq.symm step7)) step8)) rfl
  have step10 : (op (op (op (op x x) (op x x)) x) x) = (op (op x x) x) := congr (congrArg op (Eq.trans step9 (Eq.symm step1))) rfl
  have step11 : (op (op (op (op z x) z) x) (op (op (op z x) z) x)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op (op (op z x) z) x)) (op (op (op z x) z) x)) := h (op (op (op z x) z) x) (op (op (op z x) z) x) (op (op (op z x) z) x)
  have step12 : (op (op (op (op z x) z) x) (op (op z x) z)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op (op (op z x) z) x)) (op (op (op z x) z) x)) := h (op (op (op z x) z) x) (op (op z x) z) (op (op (op z x) z) x)
  have step13 : (op (op z x) (op z x)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op z x)) (op z x)) := h (op z x) (op z x) (op (op (op z x) z) x)
  have step14 : (op (op z x) (op (op (op z x) z) x)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op z x)) (op z x)) := h (op z x) (op (op (op z x) z) x) (op (op (op z x) z) x)
  have step15 : (op (op z x) (op (op (op z x) z) x)) = (op (op (op x x) (op z x)) (op z x)) := h (op z x) (op (op (op z x) z) x) x
  have step16 : (op (op z x) z) = (op (op (op x x) (op z x)) (op z x)) := h (op z x) z x
  have step17 : (op (op (op z x) (op z x)) (op (op z x) z)) = (op (op (op z x) z) (op (op z x) z)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step13 (Eq.symm step14)) step15) (Eq.symm step16))) rfl
  have step18 : (op (op (op z x) z) (op (op z x) z)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op (op z x) z)) (op (op z x) z)) := h (op (op z x) z) (op (op z x) z) (op (op (op z x) z) x)
  have step19 : (op (op (op z x) z) (op (op (op z x) z) x)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op (op z x) z)) (op (op z x) z)) := h (op (op z x) z) (op (op (op z x) z) x) (op (op (op z x) z) x)
  have step20 : (op (op (op z x) z) (op (op (op z x) z) x)) = (op (op (op x x) (op (op z x) z)) (op (op z x) z)) := h (op (op z x) z) (op (op (op z x) z) x) x
  have step21 : (op (op (op z x) z) x) = (op (op (op x x) (op (op z x) z)) (op (op z x) z)) := h (op (op z x) z) x x
  have step22 : (op (op (op (op z x) (op z x)) (op (op z x) z)) (op (op z x) z)) = (op (op (op (op z x) z) x) (op (op z x) z)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step17 step18) (Eq.symm step19)) step20) (Eq.symm step21))) rfl
  have step23 : (op (op (op z x) z) (op (op (op z x) z) x)) = (op (op (op (op z x) (op z x)) (op (op z x) z)) (op (op z x) z)) := h (op (op z x) z) (op (op (op z x) z) x) (op z x)
  have step24 : (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op x y)) = (op (op (op (op z x) z) x) (op x y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step11 (Eq.symm step12)) (Eq.symm step22)) (Eq.symm step23)) step20) (Eq.symm step21))) rfl
  have step25 : (op (op (op (op z x) z) x) (op x y)) = (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op (op (op z x) z) x)) (op (op (op z x) z) x)) := h (op (op (op z x) z) x) (op x y) (op (op (op z x) z) x)
  have step26 : (op (op (op (op (op (op z x) z) x) (op (op (op z x) z) x)) (op x y)) (op x y)) = (op (op (op (op z x) z) x) (op x y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step24 step25) (Eq.symm step12)) (Eq.symm step22)) (Eq.symm step23)) step20) (Eq.symm step21))) rfl
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step1)) step2) step10) (Eq.symm step8)) step7) (Eq.symm step6)) step5) step26) step25) (Eq.symm step12)) (Eq.symm step22)) (Eq.symm step23)) step20) (Eq.symm step21))
#print axioms c4225_4199_prove

theorem c4225_402_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L402 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op (op x x) x) x) := h x y x
  have step1 : (op x x) = (op (op (op x x) x) x) := h x x x
  have step2 : (op x x) = (op (op (op (op x x) (op x x)) x) x) := h x x (op x x)
  have step3 : (op (op x y) (op x y)) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) (Eq.trans step0 (Eq.symm step1))
  have step4 : (op (op x y) (op x y)) = (op (op (op (op (op z z) x) (op (op z z) x)) (op x y)) (op x y)) := h (op x y) (op x y) (op (op z z) x)
  have step5 : (op (op x y) (op (op z z) x)) = (op (op (op (op (op z z) x) (op (op z z) x)) (op x y)) (op x y)) := h (op x y) (op (op z z) x) (op (op z z) x)
  have step6 : (op (op x y) (op (op z z) x)) = (op (op (op x x) (op x y)) (op x y)) := h (op x y) (op (op z z) x) x
  have step7 : (op (op x y) x) = (op (op (op x x) (op x y)) (op x y)) := h (op x y) x x
  have step8 : (op (op x y) x) = (op (op x x) x) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) rfl
  have step9 : (op (op (op x x) (op x x)) x) = (op (op (op x x) x) x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step3) step4) (Eq.symm step5)) step6) (Eq.symm step7)) step8)) rfl
  have step10 : (op (op (op (op x x) (op x x)) x) x) = (op (op x x) x) := congr (congrArg op (Eq.trans step9 (Eq.symm step1))) rfl
  have step11 : (op (op x y) (op z z)) = (op (op (op (op (op z z) x) (op (op z z) x)) (op x y)) (op x y)) := h (op x y) (op z z) (op (op z z) x)
  have step12 : (op (op x y) (op z z)) = (op (op x x) (op z z)) := congr (congrArg op (Eq.trans step0 (Eq.symm step1))) rfl
  have step13 : (op (op (op x x) (op z z)) (op z z)) = (op (op x x) (op z z)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step12) step11) (Eq.symm step5)) step6) (Eq.symm step7)) step8) (Eq.symm step10)) (Eq.symm step2))) rfl
  have step14 : (op (op z z) x) = (op (op (op x x) (op z z)) (op z z)) := h (op z z) x x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step1)) step2) step10) (Eq.symm step8)) step7) (Eq.symm step6)) step5) (Eq.symm step11)) step12) (Eq.symm step13)) (Eq.symm step14))
#print axioms c4225_402_prove

theorem c402_4174_prove : (∀ (A : Type) (op : A → A → A), L402 A op → L4174 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (derived1 v0 v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived6 (op y z) x x y))
#print axioms c402_4174_prove

theorem c4225_4174_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L4174 A op) := fun A op h => c402_4174_prove A op (c4225_402_prove A op h)
#print axioms c4225_4174_prove

theorem c4225_3881_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L3881 A op) := by
  intro A op h x y
  have step0 : (op x x) = (op (op (op y y) x) x) := h x x y
  have step1 : (op (op y (op x y)) y) = (op (op (op x x) (op y (op x y))) (op y (op x y))) := h (op y (op x y)) y x
  have step2 : (op y x) = (op (op (op x x) y) y) := h y x x
  have step3 : (op y (op x y)) = (op (op (op x x) y) y) := h y (op x y) x
  have step4 : (op (op x x) (op y x)) = (op (op x x) (op y (op x y))) := congr (congrArg op rfl) (Eq.trans step2 (Eq.symm step3))
  have step5 : (op (op (op x x) (op y x)) (op y x)) = (op (op (op x x) (op y (op x y))) (op y (op x y))) := congr (congrArg op step4) (Eq.trans step2 (Eq.symm step3))
  have step6 : (op (op y x) x) = (op (op (op x x) (op y x)) (op y x)) := h (op y x) x x
  have step7 : (op y y) = (op (op (op x x) y) y) := h y y x
  have step8 : (op (op y x) x) = (op (op y y) x) := congr (congrArg op (Eq.trans step2 (Eq.symm step7))) rfl
  have step9 : (op (op (op y (op x y)) y) x) = (op (op (op y y) x) x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step1 (Eq.symm step5)) (Eq.symm step6)) step8)) rfl
  have step10 : (op (op (op y (op x y)) y) x) = (op (op (op (op (op y (op x y)) y) (op (op y (op x y)) y)) (op (op y (op x y)) y)) (op (op y (op x y)) y)) := h (op (op y (op x y)) y) x (op (op y (op x y)) y)
  have step11 : (op (op (op y (op x y)) y) (op (op y (op x y)) y)) = (op (op (op (op (op y (op x y)) y) (op (op y (op x y)) y)) (op (op y (op x y)) y)) (op (op y (op x y)) y)) := h (op (op y (op x y)) y) (op (op y (op x y)) y) (op (op y (op x y)) y)
  have step12 : (op y x) = (op (op (op (op y x) (op y x)) y) y) := h y x (op y x)
  have step13 : (op (op y x) (op y x)) = (op (op y y) (op y (op x y))) := congr (congrArg op (Eq.trans step2 (Eq.symm step7))) (Eq.trans step2 (Eq.symm step3))
  have step14 : (op (op y (op x y)) (op y (op x y))) = (op (op y y) (op y (op x y))) := congr (congrArg op (Eq.trans step3 (Eq.symm step7))) rfl
  have step15 : (op (op y (op x y)) (op y (op x y))) = (op (op (op (op (op y (op x y)) y) (op (op y (op x y)) y)) (op y (op x y))) (op y (op x y))) := h (op y (op x y)) (op y (op x y)) (op (op y (op x y)) y)
  have step16 : (op (op y (op x y)) (op (op y (op x y)) y)) = (op (op (op (op (op y (op x y)) y) (op (op y (op x y)) y)) (op y (op x y))) (op y (op x y))) := h (op y (op x y)) (op (op y (op x y)) y) (op (op y (op x y)) y)
  have step17 : (op (op y (op x y)) (op (op y (op x y)) y)) = (op (op (op x x) (op y (op x y))) (op y (op x y))) := h (op y (op x y)) (op (op y (op x y)) y) x
  have step18 : (op (op y y) y) = (op (op y (op x y)) y) := congr (congrArg op (Eq.trans step7 (Eq.symm step3))) rfl
  have step19 : (op (op (op y x) (op y x)) y) = (op (op (op y y) y) y) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step13 (Eq.symm step14)) step15) (Eq.symm step16)) step17) (Eq.symm step1)) (Eq.symm step18))) rfl
  have step20 : (op y (op x y)) = (op (op (op y y) y) y) := h y (op x y) y
  have step21 : (op (op (op (op y x) (op y x)) y) y) = (op (op y (op x y)) y) := congr (congrArg op (Eq.trans step19 (Eq.symm step20))) rfl
  have step22 : (op (op y (op x y)) (op y (op x y))) = (op (op (op y (op x y)) y) (op (op y (op x y)) y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step3 (Eq.symm step2)) step12) step21)) (Eq.trans (Eq.trans (Eq.trans step3 (Eq.symm step2)) step12) step21)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step9)) step10) (Eq.symm step11)) (Eq.symm step22)) step15) (Eq.symm step16)) step17) (Eq.symm step1))
#print axioms c4225_3881_prove

theorem c4225_4610_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L4610 A op) := by
  intro A op h x y z
  have step0 : (op (op x x) y) = (op (op (op x x) (op x x)) (op x x)) := h (op x x) y x
  have step1 : (op y z) = (op (op (op x x) y) y) := h y z x
  have step2 : (op (op (op x x) y) y) = (op (op (op (op (op x x) y) (op (op x x) y)) (op (op x x) y)) (op (op x x) y)) := h (op (op x x) y) y (op (op x x) y)
  have step3 : (op (op (op x x) y) x) = (op (op (op (op (op x x) y) (op (op x x) y)) (op (op x x) y)) (op (op x x) y)) := h (op (op x x) y) x (op (op x x) y)
  have step4 : (op (op x x) x) = (op (op (op x x) (op x x)) (op x x)) := h (op x x) x x
  have step5 : (op (op (op x x) y) x) = (op (op (op x x) x) x) := congr (congrArg op (Eq.trans step0 (Eq.symm step4))) rfl
  have step6 : (op x x) = (op (op (op x x) x) x) := h x x x
  have step7 : (op (op x x) (op y z)) = (op (op x x) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 step2) (Eq.symm step3)) step5) (Eq.symm step6))
  have step8 : (op (op (op x x) (op y z)) (op y z)) = (op (op (op x x) (op x x)) (op x x)) := congr (congrArg op step7) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 step2) (Eq.symm step3)) step5) (Eq.symm step6))
  have step9 : (op (op y z) x) = (op (op (op x x) (op y z)) (op y z)) := h (op y z) x x
  exact (Eq.trans (Eq.trans step0 (Eq.symm step8)) (Eq.symm step9))
#print axioms c4225_4610_prove

theorem c4225_4080_prove : (∀ (A : Type) (op : A → A → A), L4225 A op → L4080 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived10 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v2) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole v2) v2)) (derived1 v0 v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived10 y x x x))
#print axioms c4225_4080_prove
