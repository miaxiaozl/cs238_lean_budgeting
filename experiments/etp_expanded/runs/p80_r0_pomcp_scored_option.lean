import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L59 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z y)))
def L227 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x z)) w)
def L337 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y z))
def L1038 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op x y)) x))
def L1122 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op y y)) x))
def L1516 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) (op x (op x y)))
def L2681 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z x)) z)
def L3292 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z (op y x)))
def L3360 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y (op z z)))
def L3808 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) (op y z))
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

theorem c227_337_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L337 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v2 v0) v0 v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 v0)) v0)))
  exact (derived1 x y (op y (op y z)))
#print axioms c227_337_prove

theorem c337_3360_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L3360 A op) := by
  intro A op h x y z
  exact (h x y (op z z))
#print axioms c337_3360_prove

theorem c227_3360_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L3360 A op) := fun A op h => c337_3360_prove A op (c227_337_prove A op h)
#print axioms c227_3360_prove

theorem c337_3292_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L3292 A op) := by
  intro A op h x y z
  have step0 : (op x x) = (op x (op x x)) := h x x x
  have step1 : (op x (op x x)) = (op (op x x) (op (op x x) x)) := h x (op x x) x
  have step2 : (op y x) = (op x (op x x)) := h y x x
  have step3 : (op (op x x) x) = (op x (op x x)) := h (op x x) x x
  have step4 : (op (op y x) x) = (op x (op x x)) := h (op y x) x x
  have step5 : (op (op x x) (op (op x x) x)) = (op (op y x) (op (op y x) x)) := congr (congrArg op (Eq.trans step0 (Eq.symm step2))) (Eq.trans step3 (Eq.symm step4))
  have step6 : (op y (op y x)) = (op (op y x) (op (op y x) x)) := h y (op y x) x
  have step7 : (op x y) = (op y (op y x)) := h x y x
  have step8 : (op x y) = (op y (op y z)) := h x y z
  have step9 : (op y z) = (op z (op z x)) := h y z x
  have step10 : (op z x) = (op x (op x x)) := h z x x
  have step11 : (op z (op z x)) = (op z (op y x)) := congr (congrArg op rfl) (Eq.trans step10 (Eq.symm step2))
  have step12 : (op y (op y z)) = (op y (op z (op y x))) := congr (congrArg op rfl) (Eq.trans step9 step11)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) step5) (Eq.symm step6)) (Eq.symm step7)) step8) step12)
#print axioms c337_3292_prove

theorem c227_3292_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L3292 A op) := fun A op h => c337_3292_prove A op (c227_337_prove A op h)
#print axioms c227_3292_prove

theorem c337_3808_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L3808 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v1 v3)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v1 (op v1 v3) v2))
  exact (derived6 x y (op z y) z)
#print axioms c337_3808_prove

theorem c227_3808_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L3808 A op) := fun A op h => c337_3808_prove A op (c227_337_prove A op h)
#print axioms c227_3808_prove

theorem c227_1038_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L1038 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v2 v0) v0 v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 x (op (op y (op x y)) x) x))
#print axioms c227_1038_prove

theorem c227_6_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L6 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v2 v0) v0 v0 v0)))) (Eq.symm (h v1 v2 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 y y x))
#print axioms c227_6_prove

theorem c6_2681_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L2681 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_2681_prove

theorem c227_2681_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L2681 A op) := fun A op h => c6_2681_prove A op (c227_6_prove A op h)
#print axioms c227_2681_prove

theorem c6_1516_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1516 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1516_prove

theorem c227_1516_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L1516 A op) := fun A op h => c6_1516_prove A op (c227_6_prove A op h)
#print axioms c227_1516_prove

theorem c6_59_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L59 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_59_prove

theorem c227_59_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L59 A op) := fun A op h => c6_59_prove A op (c227_6_prove A op h)
#print axioms c227_59_prove

theorem c6_1122_prove : (∀ (A : Type) (op : A → A → A), L6 A op → L1122 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p
    have step1 : q = (op p p) := h q p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c6_1122_prove

theorem c227_1122_prove : (∀ (A : Type) (op : A → A → A), L227 A op → L1122 A op) := fun A op h => c6_1122_prove A op (c227_6_prove A op h)
#print axioms c227_1122_prove
