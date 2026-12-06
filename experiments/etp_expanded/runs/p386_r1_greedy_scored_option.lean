import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L42 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x z)
def L330 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z z))
def L334 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x z))
def L871 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x x) (op x z)))
def L1343 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op y z) z) w))
def L1835 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x x)) (op y y))
def L1964 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op y z))
def L2018 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op y u))
def L2361 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op z w))) z)
def L3543 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op z w) w))
def L3552 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op x z) y))
def L4116 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x x) = (op (op (op y z) w) u)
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

theorem c4116_871_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4116 A op → L871 A op) := by
  intro claim
  exact (by unfold L871; decide : ¬ L871 Bool m0) (claim Bool m0 (by unfold L4116; decide))
#print axioms c4116_871_disprove

theorem c4116_1835_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4116 A op → L1835 A op) := by
  intro claim
  exact (by unfold L1835; decide : ¬ L1835 Bool m0) (claim Bool m0 (by unfold L4116; decide))
#print axioms c4116_1835_disprove

theorem c4116_1964_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4116 A op → L1964 A op) := by
  intro claim
  exact (by unfold L1964; decide : ¬ L1964 Bool m0) (claim Bool m0 (by unfold L4116; decide))
#print axioms c4116_1964_disprove

theorem c4116_2361_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4116 A op → L2361 A op) := by
  intro claim
  exact (by unfold L2361; decide : ¬ L2361 Bool m0) (claim Bool m0 (by unfold L4116; decide))
#print axioms c4116_2361_disprove

theorem c4116_1343_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4116 A op → L1343 A op) := by
  intro claim
  exact (by unfold L1343; decide : ¬ L1343 Bool m0) (claim Bool m0 (by unfold L4116; decide))
#print axioms c4116_1343_disprove

theorem c4116_2018_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4116 A op → L2018 A op) := by
  intro claim
  exact (by unfold L2018; decide : ¬ L2018 Bool m0) (claim Bool m0 (by unfold L4116; decide))
#print axioms c4116_2018_disprove

theorem c334_3543_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L3543 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op y (op x (op (op z w) w))) := h x y (op (op z w) w)
  have step1 : (op y (op x (op (op z w) w))) = (op (op x (op (op z w) w)) (op y (op x (op (op z w) w)))) := h y (op x (op (op z w) w)) (op x (op (op z w) w))
  have step2 : (op (op x (op (op z w) w)) (op y (op x (op (op z w) w)))) = (op (op x (op (op z w) w)) (op x y)) := congr (congrArg op rfl) (Eq.symm step0)
  have step3 : (op (op x (op (op z w) w)) (op x y)) = (op (op x y) (op (op x (op (op z w) w)) (op x (op (op z w) w)))) := h (op x (op (op z w) w)) (op x y) (op x (op (op z w) w))
  have step4 : (op (op (op z w) w) (op x (op (op z w) w))) = (op (op x (op (op z w) w)) (op (op (op z w) w) (op x y))) := h (op (op z w) w) (op x (op (op z w) w)) (op x y)
  have step5 : (op x (op (op z w) w)) = (op (op (op z w) w) (op x y)) := h x (op (op z w) w) y
  have step6 : (op (op x (op (op z w) w)) (op (op (op z w) w) (op x y))) = (op (op x (op (op z w) w)) (op x (op (op z w) w))) := congr (congrArg op rfl) (Eq.symm step5)
  have step7 : (op (op x y) (op (op (op z w) w) (op x (op (op z w) w)))) = (op (op x y) (op (op x (op (op z w) w)) (op x (op (op z w) w)))) := congr (congrArg op rfl) (Eq.trans step4 step6)
  have step8 : (op (op (op z w) w) (op x y)) = (op (op x y) (op (op (op z w) w) (op x (op (op z w) w)))) := h (op (op z w) w) (op x y) (op x (op (op z w) w))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) step2) step3) (Eq.symm step7)) (Eq.symm step8)) (Eq.symm step5))
#print axioms c334_3543_prove

theorem c334_3552_prove : (∀ (A : Type) (op : A → A → A), L334 A op → L3552 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op y (op x x)) := h x y x
  have step1 : (op y (op x x)) = (op (op x x) (op y x)) := h y (op x x) x
  have step2 : (op y x) = (op x (op y x)) := h y x x
  have step3 : (op x (op x (op y x))) = (op x (op y x)) := congr (congrArg op rfl) (Eq.symm step2)
  have step4 : (op x x) = (op x (op x (op y x))) := h x x (op y x)
  have step5 : (op (op x x) (op y x)) = (op (op x x) (op x x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step2 (Eq.symm step3)) (Eq.symm step4))
  have step6 : (op x (op x x)) = (op (op x x) (op x x)) := h x (op x x) x
  have step7 : (op x x) = (op x (op x x)) := h x x x
  have step8 : (op x x) = (op x (op x y)) := h x x y
  have step9 : (op x (op x y)) = (op (op x y) (op x y)) := h x (op x y) y
  have step10 : (op (op x y) (op x y)) = (op (op x y) (op (op x y) (op y (op (op x z) y)))) := h (op x y) (op x y) (op y (op (op x z) y))
  have step11 : (op y (op (op x z) y)) = (op (op (op x z) y) (op y x)) := h y (op (op x z) y) x
  have step12 : (op (op x z) y) = (op y (op (op x z) y)) := h (op x z) y y
  have step13 : (op (op y (op (op x z) y)) (op x y)) = (op (op (op x z) y) (op y x)) := congr (congrArg op (Eq.symm step12)) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) step5) (Eq.symm step6)) (Eq.symm step7)) step4) step3) (Eq.symm step2))
  have step14 : (op (op x y) (op y (op (op x z) y))) = (op (op x y) (op (op y (op (op x z) y)) (op x y))) := congr (congrArg op rfl) (Eq.trans step11 (Eq.symm step13))
  have step15 : (op (op y (op (op x z) y)) (op x y)) = (op (op x y) (op (op y (op (op x z) y)) (op x y))) := h (op y (op (op x z) y)) (op x y) (op x y)
  have step16 : (op (op x y) (op (op x y) (op y (op (op x z) y)))) = (op (op x y) (op (op y (op (op x z) y)) (op x y))) := congr (congrArg op rfl) (Eq.trans step14 (Eq.symm step15))
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step1) step5) (Eq.symm step6)) (Eq.symm step7)) step8) step9) step10) step16) (Eq.symm step15)) step13) (Eq.symm step11))
#print axioms c334_3552_prove

theorem c42_3543_prove : (∀ (A : Type) (op : A → A → A), L42 A op → L3543 A op) := by
  intro A op h w x y z
  exact (h x y (op (op z w) w))
#print axioms c42_3543_prove

theorem c330_3543_prove : (∀ (A : Type) (op : A → A → A), L330 A op → L3543 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x y (op (op z w) w))
#print axioms c330_3543_prove
