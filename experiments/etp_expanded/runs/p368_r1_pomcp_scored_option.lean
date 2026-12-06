import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L391 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) y)
def L1011 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) (op w z)))
def L1087 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op y y)) z))
def L1708 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z y) w))
def L1751 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op (op z w) y))
def L2330 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y (op x y))) x)
def L3656 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op w u) w))
def L4067 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) x)
def L4161 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y x) z) y)
def L4571 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op y z)) = (op (op w z) u)
def L4574 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w w) z)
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

theorem c4161_391_prove : (∀ (A : Type) (op : A → A → A), L4161 A op → L391 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op (op y x) (op x y)) y) := h x y (op x y)
  have step1 : (op y x) = (op (op (op x y) x) x) := h y x x
  have step2 : (op (op y x) (op x y)) = (op (op (op (op x y) x) x) (op x y)) := congr (congrArg op step1) rfl
  have step3 : (op x (op x y)) = (op (op (op (op x y) x) x) (op x y)) := h x (op x y) x
  have step4 : (op (op (op y x) (op x y)) y) = (op (op x (op x y)) y) := congr (congrArg op (Eq.trans step2 (Eq.symm step3))) rfl
  have step5 : (op y (op y z)) = (op (op (op (op y z) y) (op x y)) (op y z)) := h y (op y z) (op x y)
  have step6 : (op (op x y) (op x y)) = (op (op (op (op x y) (op x y)) x) (op x y)) := h (op x y) (op x y) x
  have step7 : (op y x) = (op (op (op x y) (op x y)) x) := h y x (op x y)
  have step8 : (op (op (op (op x y) (op x y)) x) (op x y)) = (op (op (op (op x y) x) x) (op x y)) := congr (congrArg op (Eq.trans (Eq.symm step7) step1)) rfl
  have step9 : (op y x) = (op (op (op x y) (op (op y z) y)) x) := h y x (op (op y z) y)
  have step10 : (op (op (op (op x y) (op (op y z) y)) x) (op x y)) = (op (op (op (op x y) x) x) (op x y)) := congr (congrArg op (Eq.trans (Eq.symm step9) step1)) rfl
  have step11 : (op (op (op y z) y) (op x y)) = (op (op (op (op x y) (op (op y z) y)) x) (op x y)) := h (op (op y z) y) (op x y) x
  have step12 : (op (op (op x y) (op x y)) (op y z)) = (op (op (op (op y z) y) (op x y)) (op y z)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step6 step8) (Eq.symm step10)) (Eq.symm step11))) rfl
  have step13 : (op (op y (op y z)) (op x y)) = (op (op (op (op x y) (op x y)) (op y z)) (op x y)) := congr (congrArg op (Eq.trans step5 (Eq.symm step12))) rfl
  have step14 : (op (op x y) (op x y)) = (op (op (op (op x y) (op x y)) (op y z)) (op x y)) := h (op x y) (op x y) (op y z)
  have step15 : (op (op (op y (op y z)) (op x y)) y) = (op (op x (op x y)) y) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans step13 (Eq.symm step14)) step6) step8) (Eq.symm step3))) rfl
  have step16 : (op (op y z) y) = (op (op (op y (op y z)) (op x y)) y) := h (op y z) y (op x y)
  exact (Eq.trans (Eq.trans (Eq.trans step0 step4) (Eq.symm step15)) (Eq.symm step16))
#print axioms c4161_391_prove

theorem c4161_45_prove : (∀ (A : Type) (op : A → A → A), L4161 A op → L45 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op (op y x) (op z y)) y) := h x y (op z y)
  have step1 : (op y x) = (op (op (op x y) (op x y)) x) := h y x (op x y)
  have step2 : (op (op x y) (op x y)) = (op (op (op (op x y) (op x y)) x) (op x y)) := h (op x y) (op x y) x
  have step3 : (op y x) = (op (op (op x y) x) x) := h y x x
  have step4 : (op (op (op (op x y) (op x y)) x) (op x y)) = (op (op (op (op x y) x) x) (op x y)) := congr (congrArg op (Eq.trans (Eq.symm step1) step3)) rfl
  have step5 : (op x (op x y)) = (op (op (op (op x y) x) x) (op x y)) := h x (op x y) x
  have step6 : (op (op (op x y) (op x y)) x) = (op (op x (op x y)) x) := congr (congrArg op (Eq.trans (Eq.trans step2 step4) (Eq.symm step5))) rfl
  have step7 : (op (op z y) (op x y)) = (op (op (op (op x y) (op z y)) x) (op x y)) := h (op z y) (op x y) x
  have step8 : (op y x) = (op (op (op x y) (op z y)) x) := h y x (op z y)
  have step9 : (op (op (op (op x y) (op z y)) x) (op x y)) = (op (op (op (op x y) x) x) (op x y)) := congr (congrArg op (Eq.trans (Eq.symm step8) step3)) rfl
  have step10 : (op (op (op z y) (op x y)) x) = (op (op x (op x y)) x) := congr (congrArg op (Eq.trans (Eq.trans step7 step9) (Eq.symm step5))) rfl
  have step11 : (op (op y x) (op z y)) = (op (op (op (op z y) (op x y)) x) (op z y)) := congr (congrArg op (Eq.trans (Eq.trans step1 step6) (Eq.symm step10))) rfl
  have step12 : (op (op x y) (op z y)) = (op (op (op (op z y) (op x y)) x) (op z y)) := h (op x y) (op z y) x
  have step13 : (op (op (op y x) (op z y)) y) = (op (op (op x y) (op z y)) y) := congr (congrArg op (Eq.trans step11 (Eq.symm step12))) rfl
  have step14 : (op (op z y) (op z y)) = (op (op (op (op z y) (op z y)) z) (op z y)) := h (op z y) (op z y) z
  have step15 : (op y z) = (op (op (op z y) (op z y)) z) := h y z (op z y)
  have step16 : (op y z) = (op (op (op z y) (op x y)) z) := h y z (op x y)
  have step17 : (op (op (op (op z y) (op z y)) z) (op z y)) = (op (op (op (op z y) (op x y)) z) (op z y)) := congr (congrArg op (Eq.trans (Eq.symm step15) step16)) rfl
  have step18 : (op (op x y) (op z y)) = (op (op (op (op z y) (op x y)) z) (op z y)) := h (op x y) (op z y) z
  have step19 : (op (op (op z y) (op z y)) y) = (op (op (op x y) (op z y)) y) := congr (congrArg op (Eq.trans (Eq.trans step14 step17) (Eq.symm step18))) rfl
  have step20 : (op (op y z) (op z y)) = (op (op (op (op z y) (op x y)) z) (op z y)) := congr (congrArg op step16) rfl
  have step21 : (op (op (op y z) (op z y)) y) = (op (op (op z y) (op z y)) y) := congr (congrArg op (Eq.trans (Eq.trans step20 (Eq.symm step17)) (Eq.symm step14))) rfl
  have step22 : (op z y) = (op (op (op y z) (op z y)) y) := h z y (op z y)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step13) (Eq.symm step19)) (Eq.symm step21)) (Eq.symm step22))
#print axioms c4161_45_prove

theorem c4161_4067_prove : (∀ (A : Type) (op : A → A → A), L4161 A op → L4067 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c4161_4067_prove

theorem c4161_1751_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L1751 A op) := by
  intro claim
  exact (by unfold L1751; decide : ¬ L1751 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_1751_disprove

theorem c4161_2330_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L2330 A op) := by
  intro claim
  exact (by unfold L2330; decide : ¬ L2330 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_2330_disprove

theorem c4161_1011_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L1011 A op) := by
  intro claim
  exact (by unfold L1011; decide : ¬ L1011 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_1011_disprove

theorem c4161_1708_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L1708 A op) := by
  intro claim
  exact (by unfold L1708; decide : ¬ L1708 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_1708_disprove

theorem c4161_1087_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L1087 A op) := by
  intro claim
  exact (by unfold L1087; decide : ¬ L1087 Bool m0) (claim Bool m0 (by unfold L4161; decide))
#print axioms c4161_1087_disprove

theorem c4161_4574_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L4574 A op) := by
  intro claim
  exact (by unfold L4574; decide : ¬ L4574 Bool m5) (claim Bool m5 (by unfold L4161; decide))
#print axioms c4161_4574_disprove

theorem c4161_3656_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L3656 A op) := by
  intro claim
  exact (by unfold L3656; decide : ¬ L3656 Bool m5) (claim Bool m5 (by unfold L4161; decide))
#print axioms c4161_3656_disprove

theorem c4161_4571_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4161 A op → L4571 A op) := by
  intro claim
  exact (by unfold L4571; decide : ¬ L4571 Bool m5) (claim Bool m5 (by unfold L4161; decide))
#print axioms c4161_4571_disprove
