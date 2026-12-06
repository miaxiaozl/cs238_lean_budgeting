import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L314 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x z))
def L394 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) x)
def L421 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op y (op y z))))
def L705 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op x x) z)))
def L955 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z x) (op w x)))
def L2409 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op z z))) w)
def L2740 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op x z)) y)
def L2788 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y x)) y)
def L2796 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y z)) y)
def L3589 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op x y) w))
def L4511 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x y) y)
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

theorem c3589_2796_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3589 A op → L2796 A op) := by
  intro claim
  exact (by unfold L2796; decide : ¬ L2796 Bool m0) (claim Bool m0 (by unfold L3589; decide))
#print axioms c3589_2796_disprove

theorem c3589_314_prove : (∀ (A : Type) (op : A → A → A), L3589 A op → L314 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v3 v4))))) (Eq.symm (h (op (op v1 v2) v0) v3 v4 v0)))
  exact (Eq.symm (derived1 y x z x x))
#print axioms c3589_314_prove

theorem c3589_46_prove : (∀ (A : Type) (op : A → A → A), L3589 A op → L46 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v3 v4))))) (Eq.symm (h (op (op v1 v2) v0) v3 v4 v0)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived1 v0 (op v0 v1) v0 v2 v3))
  exact (derived5 x y z w)
#print axioms c3589_46_prove

theorem c46_4511_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4511 A op) := by
  intro A op h x y z
  exact (h y x (op y z) (op x y))
#print axioms c46_4511_prove

theorem c3589_4511_prove : (∀ (A : Type) (op : A → A → A), L3589 A op → L4511 A op) := fun A op h => c46_4511_prove A op (c3589_46_prove A op h)
#print axioms c3589_4511_prove

theorem c3589_2740_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3589 A op → L2740 A op) := by
  intro claim
  exact (by unfold L2740; decide : ¬ L2740 Bool m0) (claim Bool m0 (by unfold L3589; decide))
#print axioms c3589_2740_disprove

theorem c3589_955_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3589 A op → L955 A op) := by
  intro claim
  exact (by unfold L955; decide : ¬ L955 Bool m0) (claim Bool m0 (by unfold L3589; decide))
#print axioms c3589_955_disprove

theorem c3589_394_prove : (∀ (A : Type) (op : A → A → A), L3589 A op → L394 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v3 v4))))) (Eq.symm (h (op (op v1 v2) v0) v3 v4 v0)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived1 v0 (op v0 v1) v0 v2 v3))
  exact (derived5 x y (op z x) x)
#print axioms c3589_394_prove

theorem c3589_421_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3589 A op → L421 A op) := by
  intro claim
  exact (by unfold L421; decide : ¬ L421 Bool m0) (claim Bool m0 (by unfold L3589; decide))
#print axioms c3589_421_disprove

theorem c394_4511_prove : (∀ (A : Type) (op : A → A → A), L394 A op → L4511 A op) := by
  intro A op h x y z
  have step0 : (op x (op y z)) = (op (op x x) x) := h x (op y z) x
  have step1 : (op (op x x) x) = (op (op x (op x x)) (op x x)) := h (op x x) x x
  have step2 : (op x (op x x)) = (op (op x x) x) := h x (op x x) x
  have step3 : (op x (op x y)) = (op (op x x) x) := h x (op x y) x
  have step4 : (op x x) = (op (op x x) x) := h x x x
  have step5 : (op x y) = (op (op x x) x) := h x y x
  have step6 : (op (op x (op x x)) (op x x)) = (op (op x (op x y)) (op x y)) := congr (congrArg op (Eq.trans step2 (Eq.symm step3))) (Eq.trans step4 (Eq.symm step5))
  have step7 : (op (op x y) y) = (op (op x (op x y)) (op x y)) := h (op x y) y x
  exact (Eq.trans (Eq.trans (Eq.trans step0 step1) step6) (Eq.symm step7))
#print axioms c394_4511_prove

theorem c3589_2409_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3589 A op → L2409 A op) := by
  intro claim
  exact (by unfold L2409; decide : ¬ L2409 Bool m0) (claim Bool m0 (by unfold L3589; decide))
#print axioms c3589_2409_disprove

theorem c3589_705_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3589 A op → L705 A op) := by
  intro claim
  exact (by unfold L705; decide : ¬ L705 Bool m0) (claim Bool m0 (by unfold L3589; decide))
#print axioms c3589_705_disprove

theorem c3589_2788_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3589 A op → L2788 A op) := by
  intro claim
  exact (by unfold L2788; decide : ¬ L2788 Bool m0) (claim Bool m0 (by unfold L3589; decide))
#print axioms c3589_2788_disprove
