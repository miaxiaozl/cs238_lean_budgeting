import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L22 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z w))
def L592 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op x u))))
def L1365 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z x) w) u))
def L1484 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op x (op z x)))
def L2303 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x (op y y))) x)
def L3625 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z z) y))
def L3638 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w y) x))
def L3997 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op x z)) y)
def L4352 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op z (op y w))
def L4603 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op x z) z)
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

theorem c592_5_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L5 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p (op p p))))) := h (op p p) p p p p
    have step1 : p = (op p (op p (op p (op p p)))) := h p p p p p
    have step2 : (op p (op p (op p (op p (op p p))))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op (op p p) (op p p)) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op q (op (op p p) (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))
    have step5 : (op p (op q (op (op p p) (op p p)))) = (op p (op q p)) := congr (congrArg op rfl) step4
    have step6 : p = (op p (op q (op (op p p) (op p p)))) := h p (op p p) p p q
    have step7 : (op p (op p (op q p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step5) (Eq.symm step6))
    have step8 : (op p (op p (op p (op q p)))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step7 (Eq.symm step2)) (Eq.symm step0))
    have step9 : q = (op p (op p (op p (op q p)))) := h p p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step8)) (Eq.symm step9))
  exact collapse _ _
#print axioms c592_5_prove

theorem c592_2303_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L2303 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p (op p p))))) := h (op p p) p p p p
    have step1 : p = (op p (op p (op p (op p p)))) := h p p p p p
    have step2 : (op p (op p (op p (op p (op p p))))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op (op p p) (op p p)) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op q (op (op p p) (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))
    have step5 : (op p (op q (op (op p p) (op p p)))) = (op p (op q p)) := congr (congrArg op rfl) step4
    have step6 : p = (op p (op q (op (op p p) (op p p)))) := h p (op p p) p p q
    have step7 : (op p (op p (op q p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step5) (Eq.symm step6))
    have step8 : (op p (op p (op p (op q p)))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step7 (Eq.symm step2)) (Eq.symm step0))
    have step9 : q = (op p (op p (op p (op q p)))) := h p p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step8)) (Eq.symm step9))
  exact collapse _ _
#print axioms c592_2303_prove

theorem c5_1484_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1484 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op x (op z x)) (op y x)))) (congrArg (fun hole => (op x hole)) (Eq.symm (h x z)))) (Eq.symm (h x x)))))
#print axioms c5_1484_prove

theorem c592_1484_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L1484 A op) := fun A op h => c5_1484_prove A op (c592_5_prove A op h)
#print axioms c592_1484_prove

theorem c5_3997_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3997 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op z (op x z)))))))
#print axioms c5_3997_prove

theorem c592_3997_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L3997 A op) := fun A op h => c5_3997_prove A op (c592_5_prove A op h)
#print axioms c592_3997_prove

theorem c592_22_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L22 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p (op p p))))) := h (op p p) p p p p
    have step1 : p = (op p (op p (op p (op p p)))) := h p p p p p
    have step2 : (op p (op p (op p (op p (op p p))))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op (op p p) (op p p)) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op q (op (op p p) (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))
    have step5 : (op p (op q (op (op p p) (op p p)))) = (op p (op q p)) := congr (congrArg op rfl) step4
    have step6 : p = (op p (op q (op (op p p) (op p p)))) := h p (op p p) p p q
    have step7 : (op p (op p (op q p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step5) (Eq.symm step6))
    have step8 : (op p (op p (op p (op q p)))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step7 (Eq.symm step2)) (Eq.symm step0))
    have step9 : q = (op p (op p (op p (op q p)))) := h p p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step8)) (Eq.symm step9))
  exact collapse _ _
#print axioms c592_22_prove

theorem c592_7_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L7 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p (op p (op p (op p (op p p))))) := h (op p p) p p p p
    have step1 : p = (op p (op p (op p (op p p)))) := h p p p p p
    have step2 : (op p (op p (op p (op p (op p p))))) = (op p p) := congr (congrArg op rfl) (Eq.symm step1)
    have step3 : (op (op p p) (op p p)) = (op p p) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step0))) (Eq.trans (Eq.symm step2) (Eq.symm step0))
    have step4 : (op q (op (op p p) (op p p))) = (op q p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step3 (Eq.symm step2)) (Eq.symm step0))
    have step5 : (op p (op q (op (op p p) (op p p)))) = (op p (op q p)) := congr (congrArg op rfl) step4
    have step6 : p = (op p (op q (op (op p p) (op p p)))) := h p (op p p) p p q
    have step7 : (op p (op p (op q p))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.symm step5) (Eq.symm step6))
    have step8 : (op p (op p (op p (op q p)))) = (op p p) := congr (congrArg op rfl) (Eq.trans (Eq.trans step7 (Eq.symm step2)) (Eq.symm step0))
    have step9 : q = (op p (op p (op p (op q p)))) := h p p q p p
    exact (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step8)) (Eq.symm step9))
  exact collapse _ _
#print axioms c592_7_prove

theorem c7_1365_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1365 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_1365_prove

theorem c592_1365_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L1365 A op) := fun A op h => c7_1365_prove A op (c592_7_prove A op h)
#print axioms c592_1365_prove

theorem c7_4352_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4352 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4352_prove

theorem c592_4352_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L4352 A op) := fun A op h => c7_4352_prove A op (c592_7_prove A op h)
#print axioms c592_4352_prove

theorem c7_4603_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4603 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_4603_prove

theorem c592_4603_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L4603 A op) := fun A op h => c7_4603_prove A op (c592_7_prove A op h)
#print axioms c592_4603_prove

theorem c7_3638_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3638 A op) := by
  intro A op h w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3638_prove

theorem c592_3638_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L3638 A op) := fun A op h => c7_3638_prove A op (c592_7_prove A op h)
#print axioms c592_3638_prove

theorem c7_3625_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3625 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = (op p p) := h p p p
    have step1 : q = (op p p) := h q p p
    exact (Eq.trans step0 (Eq.symm step1))
  exact collapse _ _
#print axioms c7_3625_prove

theorem c592_3625_prove : (∀ (A : Type) (op : A → A → A), L592 A op → L3625 A op) := fun A op h => c7_3625_prove A op (c592_7_prove A op h)
#print axioms c592_3625_prove
