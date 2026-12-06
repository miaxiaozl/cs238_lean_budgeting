import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L762 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y y) y)))
def L1125 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op y z)) x))
def L1533 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op y (op z z)))
def L1659 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op y y) z))
def L1785 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op y w) y))
def L1910 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) (op y z))
def L2115 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) z) (op z x))
def L2214 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op x z))
def L3393 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op x (op w z)))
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

theorem c2214_7_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L7 A op) := by
  intro A op h x y z
  have step0 : x = (op (op (op x (op y z)) (op y z)) (op x (op y z))) := h (op y z) x x (op y z)
  have step1 : y = (op (op (op y z) z) (op y z)) := h z y y z
  have step2 : y = (op (op (op y (op x x)) x) (op y (op x x))) := h x y y (op x x)
  have step3 : y = (op (op (op y z) x) (op y z)) := h x y y z
  have step4 : (op (op (op (op y z) x) (op y z)) (op x x)) = (op y (op x x)) := congr (congrArg op (Eq.symm step3)) rfl
  have step5 : x = (op (op (op (op y z) x) (op y z)) (op x x)) := h (op y z) x (op y z) x
  have step6 : (op (op y (op x x)) x) = (op x x) := congr (congrArg op (Eq.trans (Eq.symm step4) (Eq.symm step5))) rfl
  have step7 : (op (op (op y (op x x)) x) (op y (op x x))) = (op (op x x) x) := congr (congrArg op step6) (Eq.trans (Eq.symm step4) (Eq.symm step5))
  have step8 : x = (op (op (op (op x x) y) y) (op x y)) := h y x (op x x) y
  have step9 : (op (op (op x x) y) y) = (op (op (op x x) y) (op (op x x) x)) := congr (congrArg op rfl) (Eq.trans step2 step7)
  have step10 : (op x x) = (op (op (op x x) y) (op (op x x) x)) := h y (op x x) x x
  have step11 : (op (op (op (op x x) y) y) (op x y)) = (op (op x x) (op x y)) := congr (congrArg op (Eq.trans step9 (Eq.symm step10))) rfl
  have step12 : (op x (op x x)) = (op (op (op x x) (op x y)) (op x x)) := congr (congrArg op (Eq.trans step8 step11)) rfl
  have step13 : x = (op (op (op x x) (op x y)) (op x x)) := h (op x y) x x x
  have step14 : (op (op x (op x x)) x) = (op x x) := congr (congrArg op (Eq.trans step12 (Eq.symm step13))) rfl
  have step15 : (op (op (op x (op x x)) x) (op x (op x x))) = (op (op x x) x) := congr (congrArg op step14) (Eq.trans step12 (Eq.symm step13))
  have step16 : x = (op (op (op x (op x x)) x) (op x (op x x))) := h x x x (op x x)
  have step17 : (op x z) = (op y z) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step16 step15) (Eq.symm step7)) (Eq.symm step2))) rfl
  have step18 : (op (op (op (op y z) z) (op y z)) (op x z)) = (op x (op y z)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step1) step2) step7) (Eq.symm step15)) (Eq.symm step16))) step17
  have step19 : x = (op (op (op (op y z) z) (op y z)) (op x z)) := h (op y z) x (op y z) z
  have step20 : (op (op x (op y z)) (op y z)) = (op x (op y z)) := congr (congrArg op (Eq.trans (Eq.symm step18) (Eq.symm step19))) rfl
  have step21 : (op (op (op x (op y z)) (op y z)) (op x (op y z))) = (op x x) := congr (congrArg op (Eq.trans (Eq.trans step20 (Eq.symm step18)) (Eq.symm step19))) (Eq.trans (Eq.symm step18) (Eq.symm step19))
  have step22 : (op (op x x) z) = (op y z) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step21) (Eq.symm step0)) step16) step15) (Eq.symm step7)) (Eq.symm step2))) rfl
  have step23 : (op (op (op x x) z) (op x x)) = (op (op y z) x) := congr (congrArg op step22) (Eq.trans (Eq.symm step21) (Eq.symm step0))
  have step24 : x = (op (op (op x x) z) (op x x)) := h z x x x
  have step25 : (op (op (op (op y z) x) (op y z)) (op (op y z) x)) = (op x x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step3) step2) step7) (Eq.symm step15)) (Eq.symm step16))) (Eq.trans (Eq.symm step23) (Eq.symm step24))
  have step26 : (op y z) = (op (op (op (op y z) x) (op y z)) (op (op y z) x)) := h (op y z) (op y z) (op y z) x
  exact (Eq.trans (Eq.trans (Eq.trans step0 step21) (Eq.symm step25)) (Eq.symm step26))
#print axioms c2214_7_prove

theorem c7_1910_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1910 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1910_prove

theorem c2214_1910_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L1910 A op) := fun A op h => c7_1910_prove A op (c2214_7_prove A op h)
#print axioms c2214_1910_prove

theorem c7_762_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L762 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_762_prove

theorem c2214_762_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L762 A op) := fun A op h => c7_762_prove A op (c2214_7_prove A op h)
#print axioms c2214_762_prove

theorem c7_2115_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2115 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_2115_prove

theorem c2214_2115_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L2115 A op) := fun A op h => c7_2115_prove A op (c2214_7_prove A op h)
#print axioms c2214_2115_prove

theorem c7_1785_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1785 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1785_prove

theorem c2214_1785_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L1785 A op) := fun A op h => c7_1785_prove A op (c2214_7_prove A op h)
#print axioms c2214_1785_prove

theorem c7_1533_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1533 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1533_prove

theorem c2214_1533_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L1533 A op) := fun A op h => c7_1533_prove A op (c2214_7_prove A op h)
#print axioms c2214_1533_prove

theorem c7_1659_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1659 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1659_prove

theorem c2214_1659_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L1659 A op) := fun A op h => c7_1659_prove A op (c2214_7_prove A op h)
#print axioms c2214_1659_prove

theorem c7_3393_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3393 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3393_prove

theorem c2214_3393_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L3393 A op) := fun A op h => c7_3393_prove A op (c2214_7_prove A op h)
#print axioms c2214_3393_prove

theorem c7_1125_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1125 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1125_prove

theorem c2214_1125_prove : (∀ (A : Type) (op : A → A → A), L2214 A op → L1125 A op) := fun A op h => c7_1125_prove A op (c2214_7_prove A op h)
#print axioms c2214_1125_prove
