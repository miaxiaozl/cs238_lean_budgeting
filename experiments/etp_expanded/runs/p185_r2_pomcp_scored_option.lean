import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L39 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y x)
def L281 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) x) y)
def L299 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) y)
def L388 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y y) y)
def L574 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op z (op x w))))
def L1053 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op y z)) z))
def L2626 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) y)) w)
def L4211 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z y) x) w)
def L4323 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op y (op z x))
def L4530 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op y y) w)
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

theorem c388_39_prove : (∀ (A : Type) (op : A → A → A), L388 A op → L39 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1))) (Eq.symm (h v2 v1)))
  exact (derived1 x x y)
#print axioms c388_39_prove

theorem c388_281_disprove : ¬ (∀ (A : Type) (op : A → A → A), L388 A op → L281 A op) := by
  intro claim
  exact (by unfold L281; decide : ¬ L281 Bool m0) (claim Bool m0 (by unfold L388; decide))
#print axioms c388_281_disprove

theorem c388_4323_prove : (∀ (A : Type) (op : A → A → A), L388 A op → L4323 A op) := by
  intro A op h x y z
  have step0 : (op x (op y x)) = (op (op (op y x) (op y x)) (op y x)) := h x (op y x)
  have step1 : (op z x) = (op (op x x) x) := h z x
  have step2 : (op y x) = (op (op x x) x) := h y x
  have step3 : (op (op z x) (op z x)) = (op (op y x) (op y x)) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op (op (op z x) (op z x)) (op z x)) = (op (op (op y x) (op y x)) (op y x)) := congr (congrArg op step3) (Eq.trans step1 (Eq.symm step2))
  have step5 : (op y (op z x)) = (op (op (op z x) (op z x)) (op z x)) := h y (op z x)
  exact (Eq.trans (Eq.trans step0 (Eq.symm step4)) (Eq.symm step5))
#print axioms c388_4323_prove

theorem c388_1053_disprove : ¬ (∀ (A : Type) (op : A → A → A), L388 A op → L1053 A op) := by
  intro claim
  exact (by unfold L1053; decide : ¬ L1053 Bool m0) (claim Bool m0 (by unfold L388; decide))
#print axioms c388_1053_disprove

theorem c388_574_disprove : ¬ (∀ (A : Type) (op : A → A → A), L388 A op → L574 A op) := by
  intro claim
  exact (by unfold L574; decide : ¬ L574 Bool m0) (claim Bool m0 (by unfold L388; decide))
#print axioms c388_574_disprove

theorem c388_2626_disprove : ¬ (∀ (A : Type) (op : A → A → A), L388 A op → L2626 A op) := by
  intro claim
  exact (by unfold L2626; decide : ¬ L2626 Bool m0) (claim Bool m0 (by unfold L388; decide))
#print axioms c388_2626_disprove

theorem c388_299_disprove : ¬ (∀ (A : Type) (op : A → A → A), L388 A op → L299 A op) := by
  intro claim
  exact (by unfold L299; decide : ¬ L299 Bool m0) (claim Bool m0 (by unfold L388; decide))
#print axioms c388_299_disprove

theorem c39_4323_prove : (∀ (A : Type) (op : A → A → A), L39 A op → L4323 A op) := by
  intro A op h x y z
  have step0 : (op (op y x) (op y x)) = (op x (op y x)) := h (op y x) x
  have step1 : (op x x) = (op z x) := h x z
  have step2 : (op x x) = (op y x) := h x y
  have step3 : (op (op z x) (op z x)) = (op (op y x) (op y x)) := congr (congrArg op (Eq.trans (Eq.symm step1) step2)) (Eq.trans (Eq.symm step1) step2)
  have step4 : (op (op z x) (op z x)) = (op y (op z x)) := h (op z x) y
  exact (Eq.trans (Eq.trans (Eq.symm step0) (Eq.symm step3)) step4)
#print axioms c39_4323_prove

theorem c388_4530_disprove : ¬ (∀ (A : Type) (op : A → A → A), L388 A op → L4530 A op) := by
  intro claim
  exact (by unfold L4530; decide : ¬ L4530 Bool m5) (claim Bool m5 (by unfold L388; decide))
#print axioms c388_4530_disprove

theorem c388_4211_disprove : ¬ (∀ (A : Type) (op : A → A → A), L388 A op → L4211 A op) := by
  intro claim
  exact (by unfold L4211; decide : ¬ L4211 Bool m5) (claim Bool m5 (by unfold L388; decide))
#print axioms c388_4211_disprove
