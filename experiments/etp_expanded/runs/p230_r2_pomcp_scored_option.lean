import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L549 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op x (op w x))))
def L1588 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op x z)))
def L1619 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op w y)))
def L1755 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op x x) x))
def L2192 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) y) (op w z))
def L2345 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y (op y z))) z)
def L3079 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x y) y) y) y)
def L3653 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op w u) x))
def L4412 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op y z) y)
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

theorem c6_3079_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3079 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3079_prove

theorem c7_1619_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1619 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1619_prove

theorem c7_549_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L549 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_549_prove

theorem c1588_1755_prove : (∀ (A : Type) (op : A → A → A), L1588 A op → L1755 A op) := by
  intro A op h x y z
  have step0 : x = (op (op (op (op y z) (op (op x x) x)) (op x x)) (op (op x x) (op x (op x x)))) := h x (op (op y z) (op (op x x) x)) (op x x)
  have step1 : (op x x) = (op (op (op x x) x) (op x (op (op x x) x))) := h (op x x) (op x x) x
  have step2 : (op (op (op y z) (op (op x x) x)) (op (op (op x x) x) (op x (op (op x x) x)))) = (op (op (op y z) (op (op x x) x)) (op x x)) := congr (congrArg op rfl) (Eq.symm step1)
  have step3 : x = (op (op (op y z) (op (op x x) x)) (op (op (op x x) x) (op x (op (op x x) x)))) := h x (op y z) (op (op x x) x)
  have step4 : x = (op (op x x) (op x (op x x))) := h x x x
  have step5 : (op (op (op (op y z) (op (op x x) x)) (op x x)) (op (op x x) (op x (op x x)))) = (op x x) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step3))) (Eq.symm step4)
  have step6 : (op y z) = (op (op x (op (op x x) x)) (op (op (op x x) x) (op (op y z) (op (op x x) x)))) := h (op y z) x (op (op x x) x)
  have step7 : (op (op x x) (op (op (op y z) (op (op x x) x)) (op x x))) = (op (op x x) x) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step3))
  have step8 : (op (op (op (op y z) (op (op x x) x)) (op x x)) (op (op x x) (op (op (op y z) (op (op x x) x)) (op x x)))) = (op x (op (op x x) x)) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step3))) step7
  have step9 : (op (op y z) (op (op x x) x)) = (op (op (op (op y z) (op (op x x) x)) (op x x)) (op (op x x) (op (op (op y z) (op (op x x) x)) (op x x)))) := h (op (op y z) (op (op x x) x)) (op (op y z) (op (op x x) x)) (op x x)
  have step10 : (op (op (op x x) x) (op x (op (op x x) x))) = (op (op (op x x) x) (op (op y z) (op (op x x) x))) := congr (congrArg op rfl) (Eq.trans (Eq.symm step8) (Eq.symm step9))
  have step11 : (op (op x (op (op x x) x)) (op (op (op x x) x) (op (op y z) (op (op x x) x)))) = (op (op (op y z) (op (op x x) x)) (op x x)) := congr (congrArg op (Eq.trans (Eq.symm step8) (Eq.symm step9))) (Eq.trans (Eq.symm step10) (Eq.symm step1))
  have step12 : (op (op x x) x) = (op x x) := congr (congrArg op (Eq.trans (Eq.symm step5) (Eq.symm step0))) rfl
  have step13 : (op (op y z) (op (op x x) x)) = (op x x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step6 step11) (Eq.symm step2)) (Eq.symm step3))) (Eq.trans (Eq.trans step12 (Eq.symm step5)) (Eq.symm step0))
  exact (Eq.trans (Eq.trans step0 step5) (Eq.symm step13))
#print axioms c1588_1755_prove

theorem c6_1755_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1755 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1755_prove

theorem c1588_1619_prove : (∀ (A : Type) (op : A → A → A), L1588 A op → L1619 A op) := by
  intro A op h w x y z
  have step0 : x = (op (op w (op w w)) (op (op w w) (op x (op w w)))) := h x w (op w w)
  have step1 : w = (op (op w (op w y)) (op (op w y) (op w (op w y)))) := h w w (op w y)
  have step2 : (op w y) = (op (op (op y z) (op w (op w y))) (op (op w (op w y)) (op (op w y) (op w (op w y))))) := h (op w y) (op y z) (op w (op w y))
  have step3 : (op (op (op y z) (op w (op w y))) (op (op w (op w y)) (op (op w y) (op w (op w y))))) = (op (op (op y z) (op w (op w y))) w) := congr (congrArg op rfl) (Eq.symm step1)
  have step4 : (op w (op (op (op y z) (op w (op w y))) w)) = (op w (op w y)) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step2))
  have step5 : (op (op w y) (op w (op w y))) = (op (op (op (op y z) (op w (op w y))) w) (op w (op (op (op y z) (op w (op w y))) w))) := congr (congrArg op (Eq.trans step2 step3)) (Eq.symm step4)
  have step6 : (op (op y z) (op w (op w y))) = (op (op (op (op y z) (op w (op w y))) w) (op w (op (op (op y z) (op w (op w y))) w))) := h (op (op y z) (op w (op w y))) (op (op y z) (op w (op w y))) w
  have step7 : (op (op w (op w y)) (op (op w y) (op w (op w y)))) = (op (op w (op w y)) (op (op y z) (op w (op w y)))) := congr (congrArg op rfl) (Eq.trans step5 (Eq.symm step6))
  have step8 : w = (op (op w y) (op y (op w y))) := h w w y
  have step9 : (op (op w (op w y)) (op (op w y) (op y (op w y)))) = (op (op w (op w y)) w) := congr (congrArg op rfl) (Eq.symm step8)
  have step10 : y = (op (op w (op w y)) (op (op w y) (op y (op w y)))) := h y w (op w y)
  have step11 : (op w (op (op w (op w y)) w)) = (op w y) := congr (congrArg op rfl) (Eq.trans (Eq.symm step9) (Eq.symm step10))
  have step12 : (op (op (op (op y z) (op w (op w y))) w) (op w (op (op w (op w y)) w))) = (op (op w y) (op w y)) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step2))) step11
  have step13 : (op w (op w y)) = (op (op (op (op y z) (op w (op w y))) w) (op w (op (op w (op w y)) w))) := h (op w (op w y)) (op (op y z) (op w (op w y))) w
  have step14 : (op (op w y) (op (op w y) (op w y))) = (op (op (op (op y z) (op w (op w y))) w) (op w (op (op (op y z) (op w (op w y))) w))) := congr (congrArg op (Eq.trans step2 step3)) (Eq.trans (Eq.trans (Eq.symm step12) (Eq.symm step13)) (Eq.symm step4))
  have step15 : (op (op (op w y) (op w y)) (op (op w y) (op (op w y) (op w y)))) = (op (op w (op w y)) (op (op y z) (op w (op w y)))) := congr (congrArg op (Eq.trans (Eq.symm step12) (Eq.symm step13))) (Eq.trans step14 (Eq.symm step6))
  have step16 : (op w y) = (op (op (op w y) (op w y)) (op (op w y) (op (op w y) (op w y)))) := h (op w y) (op w y) (op w y)
  have step17 : (op w y) = (op (op (op (op y z) (op w (op w y))) (op w (op w y))) (op (op w (op w y)) (op (op w y) (op w (op w y))))) := h (op w y) (op (op y z) (op w (op w y))) (op w (op w y))
  have step18 : (op y (op w (op w y))) = (op (op (op w (op w y)) w) (op w (op (op (op y z) (op w (op w y))) w))) := congr (congrArg op (Eq.trans step10 step9)) (Eq.symm step4)
  have step19 : (op (op y z) (op w (op w y))) = (op (op (op w (op w y)) w) (op w (op (op (op y z) (op w (op w y))) w))) := h (op (op y z) (op w (op w y))) (op w (op w y)) w
  have step20 : (op (op w (op w y)) (op y (op w (op w y)))) = (op (op w (op w y)) (op (op y z) (op w (op w y)))) := congr (congrArg op rfl) (Eq.trans step18 (Eq.symm step19))
  have step21 : (op (op (op (op y z) (op w (op w y))) (op w (op w y))) (op (op w (op w y)) (op y (op w (op w y))))) = (op (op (op (op y z) (op w (op w y))) (op w (op w y))) (op (op w (op w y)) (op (op w y) (op w (op w y))))) := congr (congrArg op rfl) (Eq.trans step20 (Eq.symm step7))
  have step22 : y = (op (op (op (op y z) (op w (op w y))) (op w (op w y))) (op (op w (op w y)) (op y (op w (op w y))))) := h y (op (op y z) (op w (op w y))) (op w (op w y))
  have step23 : (op w w) = (op w y) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 step7) (Eq.symm step15)) (Eq.symm step16)) step17) (Eq.symm step21)) (Eq.symm step22))
  have step24 : (op w (op w w)) = (op w y) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step23 step17) (Eq.symm step21)) (Eq.symm step22))
  have step25 : (op x (op w w)) = (op x w) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step23 step16) step15) (Eq.symm step7)) (Eq.symm step1))
  have step26 : (op x w) = (op (op w w) (op w (op (op x w) w))) := h (op x w) w w
  have step27 : (op w (op w y)) = (op w y) := congr (congrArg op rfl) (Eq.trans (Eq.trans step17 (Eq.symm step21)) (Eq.symm step22))
  have step28 : (op (op x w) w) = (op (op x w) (op w (op (op (op y z) (op w (op w y))) w))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step1 step7) (Eq.symm step15)) (Eq.symm step16)) (Eq.symm step27)) (Eq.symm step4))
  have step29 : (op (op y z) (op w (op w y))) = (op (op x w) (op w (op (op (op y z) (op w (op w y))) w))) := h (op (op y z) (op w (op w y))) x w
  have step30 : (op y z) = (op (op (op (op y z) (op w (op w y))) (op w (op w y))) (op (op w (op w y)) (op (op y z) (op w (op w y))))) := h (op y z) (op (op y z) (op w (op w y))) (op w (op w y))
  have step31 : (op (op (op (op y z) (op w (op w y))) (op w (op w y))) (op (op w (op w y)) (op (op y z) (op w (op w y))))) = (op (op (op (op y z) (op w (op w y))) (op w (op w y))) (op (op w (op w y)) (op (op w y) (op w (op w y))))) := congr (congrArg op rfl) (Eq.symm step7)
  have step32 : (op (op y z) (op w (op w y))) = (op w y) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step30 step31) (Eq.symm step17)) step16) step15) (Eq.symm step7)) (Eq.symm step1))) (Eq.trans (Eq.trans (Eq.trans step27 step17) (Eq.symm step21)) (Eq.symm step22))
  have step33 : (op w (op (op x w) w)) = (op w y) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step28 (Eq.symm step29)) step32) step17) (Eq.symm step21)) (Eq.symm step22))
  have step34 : (op (op w w) (op w (op (op x w) w))) = (op w y) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step23 step16) step15) (Eq.symm step7)) (Eq.symm step1))) (Eq.trans (Eq.trans (Eq.trans step33 step17) (Eq.symm step21)) (Eq.symm step22))
  have step35 : (op (op w w) (op x (op w w))) = (op w y) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step23 step16) step15) (Eq.symm step7)) (Eq.symm step1))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step25 step26) step34) step17) (Eq.symm step21)) (Eq.symm step22))
  have step36 : (op (op w (op w w)) (op (op w w) (op x (op w w)))) = (op w y) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step24 step16) step15) (Eq.symm step7)) (Eq.symm step1))) (Eq.trans (Eq.trans (Eq.trans step35 step17) (Eq.symm step21)) (Eq.symm step22))
  exact (Eq.trans (Eq.trans step0 step36) (Eq.symm step32))
#print axioms c1588_1619_prove

theorem c7_2192_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2192 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2192_prove

theorem c1588_4412_prove : (∀ (A : Type) (op : A → A → A), L1588 A op → L4412 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op (op x (op x y)) (op x y)) (op (op x y) (op (op x y) (op x y)))) := h (op x y) (op x (op x y)) (op x y)
  have step1 : x = (op (op x (op x y)) (op (op x y) (op x (op x y)))) := h x x (op x y)
  have step2 : (op x (op x y)) = (op (op (op x (op x y)) x) (op x (op (op x (op x y)) x))) := h (op x (op x y)) (op x (op x y)) x
  have step3 : x = (op (op x y) (op y (op x y))) := h x x y
  have step4 : (op (op x (op x y)) (op (op x y) (op y (op x y)))) = (op (op x (op x y)) x) := congr (congrArg op rfl) (Eq.symm step3)
  have step5 : y = (op (op x (op x y)) (op (op x y) (op y (op x y)))) := h y x (op x y)
  have step6 : (op x (op (op x (op x y)) x)) = (op x y) := congr (congrArg op rfl) (Eq.trans (Eq.symm step4) (Eq.symm step5))
  have step7 : (op (op (op x (op x y)) x) (op x (op (op x (op x y)) x))) = (op y (op x y)) := congr (congrArg op (Eq.trans (Eq.symm step4) (Eq.symm step5))) step6
  have step8 : (op (op x y) (op x (op x y))) = (op (op x y) (op y (op x y))) := congr (congrArg op rfl) (Eq.trans step2 step7)
  have step9 : (op (op x (op x y)) (op (op x y) (op x (op x y)))) = (op (op x (op x y)) x) := congr (congrArg op rfl) (Eq.trans step8 (Eq.symm step3))
  have step10 : (op x x) = (op x y) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step1 step9) (Eq.symm step4)) (Eq.symm step5))
  have step11 : (op (op x y) (op x y)) = (op (op x x) (op x (op (op x (op x y)) x))) := congr (congrArg op (Eq.symm step10)) (Eq.symm step6)
  have step12 : (op x (op x y)) = (op (op x x) (op x (op (op x (op x y)) x))) := h (op x (op x y)) x x
  have step13 : (op x (op x x)) = (op x (op x y)) := congr (congrArg op rfl) step10
  have step14 : (op (op x y) (op (op x y) (op x y))) = (op (op x x) (op x (op x x))) := congr (congrArg op (Eq.symm step10)) (Eq.trans (Eq.trans step11 (Eq.symm step12)) (Eq.symm step13))
  have step15 : (op (op y z) x) = (op (op y z) y) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step1 step9) (Eq.symm step4)) (Eq.symm step5))
  have step16 : (op (op (op y z) x) (op x (op (op x (op x y)) x))) = (op (op (op y z) y) (op x y)) := congr (congrArg op step15) step6
  have step17 : (op x (op x y)) = (op (op (op y z) x) (op x (op (op x (op x y)) x))) := h (op x (op x y)) (op y z) x
  have step18 : (op (op x y) (op (op (op y z) y) (op x y))) = (op (op x x) (op x (op x x))) := congr (congrArg op (Eq.symm step10)) (Eq.trans (Eq.trans (Eq.symm step16) (Eq.symm step17)) (Eq.symm step13))
  have step19 : (op (op (op x (op x y)) (op x y)) (op (op x y) (op (op x y) (op x y)))) = (op (op (op x (op x y)) (op x y)) (op (op x y) (op (op (op y z) y) (op x y)))) := congr (congrArg op rfl) (Eq.trans step14 (Eq.symm step18))
  have step20 : (op (op y z) y) = (op (op (op x (op x y)) (op x y)) (op (op x y) (op (op (op y z) y) (op x y)))) := h (op (op y z) y) (op x (op x y)) (op x y)
  have step21 : (op (op y z) y) = (op (op (op (op y z) y) (op x y)) (op (op x y) (op (op (op y z) y) (op x y)))) := h (op (op y z) y) (op (op y z) y) (op x y)
  have step22 : x = (op (op x x) (op x (op x x))) := h x x x
  have step23 : (op (op (op (op y z) y) (op x y)) (op (op x y) (op (op (op y z) y) (op x y)))) = (op (op x (op x y)) x) := congr (congrArg op (Eq.trans (Eq.symm step16) (Eq.symm step17))) (Eq.trans step18 (Eq.symm step22))
  have step24 : (op x (op x y)) = (op x y) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step19) (Eq.symm step20)) step21) step23) (Eq.symm step4)) (Eq.symm step5))
  exact (Eq.trans (Eq.trans (Eq.trans step24 step0) step19) (Eq.symm step20))
#print axioms c1588_4412_prove

theorem c2_3079_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3079 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_3079_prove

theorem c1588_2345_prove : (∀ (A : Type) (op : A → A → A), L1588 A op → L2345 A op) := by
  intro A op h x y z
  have step0 : x = (op (op (op (op y (op y (op y z))) z) (op (op y (op y (op y z))) z)) (op (op (op y (op y (op y z))) z) (op x (op (op y (op y (op y z))) z)))) := h x (op (op y (op y (op y z))) z) (op (op y (op y (op y z))) z)
  have step1 : (op y z) = (op (op (op y (op y (op y z))) (op y (op y z))) (op (op y (op y z)) (op (op y z) (op y (op y z))))) := h (op y z) (op y (op y (op y z))) (op y (op y z))
  have step2 : y = (op (op y z) (op z (op y z))) := h y y z
  have step3 : (op (op y (op y z)) (op (op y z) (op z (op y z)))) = (op (op y (op y z)) y) := congr (congrArg op rfl) (Eq.symm step2)
  have step4 : z = (op (op y (op y z)) (op (op y z) (op z (op y z)))) := h z y (op y z)
  have step5 : y = (op (op y (op y z)) (op (op y z) (op y (op y z)))) := h y y (op y z)
  have step6 : (op (op y (op y (op y z))) (op (op y (op y z)) (op (op y z) (op y (op y z))))) = (op (op y (op y (op y z))) y) := congr (congrArg op rfl) (Eq.symm step5)
  have step7 : (op y z) = (op (op y (op y (op y z))) (op (op y (op y z)) (op (op y z) (op y (op y z))))) := h (op y z) y (op y (op y z))
  have step8 : (op y (op (op y (op y (op y z))) y)) = (op y (op y z)) := congr (congrArg op rfl) (Eq.trans (Eq.symm step6) (Eq.symm step7))
  have step9 : (op (op (op y (op y z)) y) (op y (op (op y (op y (op y z))) y))) = (op z (op y (op y z))) := congr (congrArg op (Eq.trans (Eq.symm step3) (Eq.symm step4))) step8
  have step10 : (op y (op y (op y z))) = (op (op (op y (op y z)) y) (op y (op (op y (op y (op y z))) y))) := h (op y (op y (op y z))) (op y (op y z)) y
  have step11 : (op (op y (op y z)) (op z (op y (op y z)))) = (op (op y (op y z)) (op y (op y (op y z)))) := congr (congrArg op rfl) (Eq.trans (Eq.symm step9) (Eq.symm step10))
  have step12 : (op (op (op y (op y (op y z))) y) (op y (op (op y (op y (op y z))) y))) = (op (op y z) (op y (op y z))) := congr (congrArg op (Eq.trans (Eq.symm step6) (Eq.symm step7))) step8
  have step13 : (op y (op y (op y z))) = (op (op (op y (op y (op y z))) y) (op y (op (op y (op y (op y z))) y))) := h (op y (op y (op y z))) (op y (op y (op y z))) y
  have step14 : (op (op y (op y z)) (op (op y z) (op y (op y z)))) = (op (op y (op y z)) (op y (op y (op y z)))) := congr (congrArg op rfl) (Eq.trans (Eq.symm step12) (Eq.symm step13))
  have step15 : (op (op (op y (op y (op y z))) (op y (op y z))) (op (op y (op y z)) (op z (op y (op y z))))) = (op (op (op y (op y (op y z))) (op y (op y z))) (op (op y (op y z)) (op (op y z) (op y (op y z))))) := congr (congrArg op rfl) (Eq.trans step11 (Eq.symm step14))
  have step16 : z = (op (op (op y (op y (op y z))) (op y (op y z))) (op (op y (op y z)) (op z (op y (op y z))))) := h z (op y (op y (op y z))) (op y (op y z))
  have step17 : (op y (op y z)) = (op y z) := congr (congrArg op rfl) (Eq.trans (Eq.trans step1 (Eq.symm step15)) (Eq.symm step16))
  have step18 : (op y (op y (op y z))) = (op y z) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step17 step1) (Eq.symm step15)) (Eq.symm step16))
  have step19 : (op y z) = (op (op (op y z) (op y z)) (op (op y z) (op (op y z) (op y z)))) := h (op y z) (op y z) (op y z)
  have step20 : (op y (op (op y (op y z)) y)) = (op y z) := congr (congrArg op rfl) (Eq.trans (Eq.symm step3) (Eq.symm step4))
  have step21 : (op (op (op y (op y (op y z))) y) (op y (op (op y (op y z)) y))) = (op (op y z) (op y z)) := congr (congrArg op (Eq.trans (Eq.symm step6) (Eq.symm step7))) step20
  have step22 : (op y (op y z)) = (op (op (op y (op y (op y z))) y) (op y (op (op y (op y z)) y))) := h (op y (op y z)) (op y (op y (op y z))) y
  have step23 : (op (op y z) (op (op y z) (op y z))) = (op (op y z) (op y (op y z))) := congr (congrArg op rfl) (Eq.trans (Eq.symm step21) (Eq.symm step22))
  have step24 : (op (op (op y z) (op y z)) (op (op y z) (op (op y z) (op y z)))) = (op (op y (op y z)) (op y (op y (op y z)))) := congr (congrArg op (Eq.trans (Eq.symm step21) (Eq.symm step22))) (Eq.trans (Eq.trans step23 (Eq.symm step12)) (Eq.symm step13))
  have step25 : (op (op y (op y (op y z))) z) = (op y z) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step18 step19) step24) (Eq.symm step14)) (Eq.symm step5))) rfl
  have step26 : (op (op (op y (op y (op y z))) z) (op (op y (op y (op y z))) z)) = (op y z) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step25 step19) step24) (Eq.symm step14)) (Eq.symm step5))) (Eq.trans (Eq.trans (Eq.trans step25 step1) (Eq.symm step15)) (Eq.symm step16))
  have step27 : (op x (op (op y (op y (op y z))) z)) = (op x y) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step25 step19) step24) (Eq.symm step14)) (Eq.symm step5))
  have step28 : (op x y) = (op (op x y) (op y (op (op x y) y))) := h (op x y) x y
  have step29 : (op (op (op y (op y (op y z))) z) y) = (op y z) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step25 step19) step24) (Eq.symm step14)) (Eq.symm step5))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step5 step14) (Eq.symm step24)) (Eq.symm step19)) step1) (Eq.symm step15)) (Eq.symm step16))
  have step30 : (op y (op (op (op y (op y (op y z))) z) y)) = (op y z) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans step29 step1) (Eq.symm step15)) (Eq.symm step16))
  have step31 : (op (op x y) y) = (op (op x y) (op y (op (op (op y (op y (op y z))) z) y))) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans step5 step14) (Eq.symm step24)) (Eq.symm step19)) (Eq.symm step30))
  have step32 : (op (op y (op y (op y z))) z) = (op (op x y) (op y (op (op (op y (op y (op y z))) z) y))) := h (op (op y (op y (op y z))) z) x y
  have step33 : (op y (op (op x y) y)) = (op y z) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step31 (Eq.symm step32)) step25) step1) (Eq.symm step15)) (Eq.symm step16))
  have step34 : (op (op x y) (op y (op (op x y) y))) = (op (op x y) (op y (op (op (op y (op y (op y z))) z) y))) := congr (congrArg op rfl) (Eq.trans step33 (Eq.symm step30))
  have step35 : (op (op (op y (op y (op y z))) z) (op x (op (op y (op y (op y z))) z))) = (op y z) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step25 step19) step24) (Eq.symm step14)) (Eq.symm step5))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step27 step28) step34) (Eq.symm step32)) step25) step1) (Eq.symm step15)) (Eq.symm step16))
  have step36 : (op (op (op (op y (op y (op y z))) z) (op (op y (op y (op y z))) z)) (op (op (op y (op y (op y z))) z) (op x (op (op y (op y (op y z))) z)))) = (op y z) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step26 step19) step24) (Eq.symm step14)) (Eq.symm step5))) (Eq.trans (Eq.trans (Eq.trans step35 step1) (Eq.symm step15)) (Eq.symm step16))
  exact (Eq.trans (Eq.trans step0 step36) (Eq.symm step25))
#print axioms c1588_2345_prove

theorem c2_549_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L549 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_549_prove

theorem c7_3653_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3653 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3653_prove

theorem c2_1619_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1619 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1619_prove

theorem c7_1755_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1755 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1755_prove

theorem c2_2345_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2345 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2345_prove

theorem c6_1619_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1619 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1619_prove

theorem c2_1755_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1755 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1755_prove

theorem c6_549_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L549 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_549_prove

theorem c6_3653_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L3653 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_3653_prove

theorem c6_2192_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2192 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2192_prove

theorem c7_2345_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2345 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2345_prove

theorem c6_4412_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L4412 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_4412_prove

theorem c2_2192_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2192 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2192_prove

theorem c6_2345_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2345 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2345_prove

theorem c2_4412_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4412 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4412_prove
