import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L39 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y x)
def L333 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op x y))
def L336 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y y))
def L512 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op y (op x z))))
def L1112 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op x y)) x))
def L1641 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op (op y z) y))
def L2229 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op w z))
def L2571 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) y)) x)
def L3350 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op x (op z z)))
def L3353 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y (op x y)))
def L4157 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op y x) y) x)
def L4554 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op z w) z)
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

theorem c4554_2571_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4554 A op → L2571 A op) := by
  intro claim
  exact (by unfold L2571; decide : ¬ L2571 Bool m0) (claim Bool m0 (by unfold L4554; decide))
#print axioms c4554_2571_disprove

theorem c4554_2229_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4554 A op → L2229 A op) := by
  intro claim
  exact (by unfold L2229; decide : ¬ L2229 Bool m0) (claim Bool m0 (by unfold L4554; decide))
#print axioms c4554_2229_disprove

theorem c4554_1641_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4554 A op → L1641 A op) := by
  intro claim
  exact (by unfold L1641; decide : ¬ L1641 Bool m0) (claim Bool m0 (by unfold L4554; decide))
#print axioms c4554_1641_disprove

theorem c4554_1112_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4554 A op → L1112 A op) := by
  intro claim
  exact (by unfold L1112; decide : ¬ L1112 Bool m0) (claim Bool m0 (by unfold L4554; decide))
#print axioms c4554_1112_disprove

theorem c4554_3350_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4554 A op → L3350 A op) := by
  intro claim
  exact (by unfold L3350; decide : ¬ L3350 Bool m10) (claim Bool m10 (by unfold L4554; decide))
#print axioms c4554_3350_disprove

theorem c4554_4157_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4554 A op → L4157 A op) := by
  intro claim
  exact (by unfold L4157; decide : ¬ L4157 Bool m10) (claim Bool m10 (by unfold L4554; decide))
#print axioms c4554_4157_disprove

theorem c4554_512_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4554 A op → L512 A op) := by
  intro claim
  exact (by unfold L512; decide : ¬ L512 Bool m0) (claim Bool m0 (by unfold L4554; decide))
#print axioms c4554_512_disprove

theorem c336_3353_prove : (∀ (A : Type) (op : A → A → A), L336 A op → L3353 A op) := by
  intro A op h x y
  have step0 : (op x y) = (op y (op y y)) := h x y
  have step1 : (op y y) = (op y (op y y)) := h y y
  have step2 : (op y (op y y)) = (op y (op x y)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step0))
  have step3 : (op y (op y (op x y))) = (op y (op x y)) := congr (congrArg op rfl) (Eq.trans (Eq.symm step2) (Eq.symm step0))
  exact (Eq.trans (Eq.trans step0 step2) (Eq.symm step3))
#print axioms c336_3353_prove

theorem c333_3353_prove : (∀ (A : Type) (op : A → A → A), L333 A op → L3353 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h x y)))) (Eq.symm (h x y)))))
#print axioms c333_3353_prove
