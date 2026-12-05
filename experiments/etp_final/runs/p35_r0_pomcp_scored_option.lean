import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L85 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op x w)))
def L370 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) x)
def L943 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) (op x x)))
def L1992 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op x x))
def L3059 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) y) y) y)
def L3095 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) z) z) z)
def L4434 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op x x) z)
def L4440 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op x z) z)
def L4448 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op y z) x)
def L4586 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) x) = (op (op x y) z)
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

theorem c3095_4586_prove : (∀ (A : Type) (op : A → A → A), L3095 A op → L4586 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op (op (op (op x y) z) x) x) x) := h (op x y) z x
  have step1 : (op x x) = (op (op (op (op (op x x) x) y) y) y) := h (op x x) x y
  have step2 : (op (op x x) y) = (op (op (op (op (op (op x x) x) y) y) y) y) := congr (congrArg op step1) rfl
  have step3 : (op (op x x) x) = (op (op (op (op (op (op x x) x) y) y) y) y) := h (op (op x x) x) y y
  have step4 : (op (op (op x x) y) y) = (op (op (op x x) x) y) := congr (congrArg op (Eq.trans step2 (Eq.symm step3))) rfl
  have step5 : (op (op (op (op x x) y) y) y) = (op (op (op (op x x) x) y) y) := congr (congrArg op step4) rfl
  have step6 : x = (op (op (op (op x x) y) y) y) := h x x y
  have step7 : (op (op (op (op (op x x) x) y) y) y) = (op x y) := congr (congrArg op (Eq.trans (Eq.symm step5) (Eq.symm step6))) rfl
  have step8 : (op (op (op (op (op (op x y) z) x) x) x) x) = (op (op x x) x) := congr (congrArg op (Eq.trans (Eq.trans (Eq.symm step0) (Eq.symm step7)) (Eq.symm step1))) rfl
  have step9 : (op (op x y) z) = (op (op (op (op (op (op x y) z) x) x) x) x) := h (op (op x y) z) x x
  exact (Eq.trans (Eq.symm step8) (Eq.symm step9))
#print axioms c3095_4586_prove

theorem c3095_3059_prove : (∀ (A : Type) (op : A → A → A), L3095 A op → L3059 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3095_3059_prove

theorem c3095_4448_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3095 A op → L4448 A op) := by
  intro claim
  exact (by unfold L4448; decide : ¬ L4448 Bool m3) (claim Bool m3 (by unfold L3095; decide))
#print axioms c3095_4448_disprove

theorem c3095_1992_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3095 A op → L1992 A op) := by
  intro claim
  exact (by unfold L1992; decide : ¬ L1992 Bool m3) (claim Bool m3 (by unfold L3095; decide))
#print axioms c3095_1992_disprove

theorem c3095_943_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3095 A op → L943 A op) := by
  intro claim
  exact (by unfold L943; decide : ¬ L943 Bool m3) (claim Bool m3 (by unfold L3095; decide))
#print axioms c3095_943_disprove

theorem c3095_370_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3095 A op → L370 A op) := by
  intro claim
  exact (by unfold L370; decide : ¬ L370 Bool m3) (claim Bool m3 (by unfold L3095; decide))
#print axioms c3095_370_disprove

theorem c3095_85_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3095 A op → L85 A op) := by
  intro claim
  exact (by unfold L85; decide : ¬ L85 Bool m3) (claim Bool m3 (by unfold L3095; decide))
#print axioms c3095_85_disprove

theorem c27_4586_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L4586 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x x))) (Eq.symm (Eq.trans rfl (Eq.symm (h x y z)))))
#print axioms c27_4586_prove

theorem c3095_4434_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3095 A op → L4434 A op) := by
  intro claim
  exact (by unfold L4434; decide : ¬ L4434 Bool m3) (claim Bool m3 (by unfold L3095; decide))
#print axioms c3095_4434_disprove

theorem c3095_4440_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3095 A op → L4440 A op) := by
  intro claim
  exact (by unfold L4440; decide : ¬ L4440 Bool m3) (claim Bool m3 (by unfold L3095; decide))
#print axioms c3095_4440_disprove
