import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L349 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y w))
def L445 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op y (op z w))))
def L808 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w w) z)))
def L2245 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x (op y x))) z)
def L3238 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) z) y)
def L3606 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op y y) w))
def L3696 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) (op x z))
def L4059 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w u)) x)
def L4163 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op y x) z) w)
def L4333 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op z (op y w))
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

theorem c4163_41_prove : (∀ (A : Type) (op : A → A → A), L4163 A op → L41 A op) := by
  intro A op h x y z
  have step0 : (op x x) = (op (op (op x x) (op x x)) (op y z)) := h (op y z) x x (op x x)
  have step1 : (op z y) = (op (op (op y z) (op x x)) (op x x)) := h (op x x) z y (op x x)
  have step2 : (op (op z y) (op x x)) = (op (op (op (op y z) (op x x)) (op x x)) (op x x)) := congr (congrArg op step1) rfl
  have step3 : (op (op x x) (op y z)) = (op (op (op (op y z) (op x x)) (op x x)) (op x x)) := h (op x x) (op x x) (op y z) (op x x)
  have step4 : (op x (op x x)) = (op (op (op (op x x) x) x) x) := h x x (op x x) x
  have step5 : (op x x) = (op (op (op x x) x) x) := h x x x x
  have step6 : (op (op (op (op x x) x) x) x) = (op (op x x) x) := congr (congrArg op (Eq.symm step5)) rfl
  have step7 : (op (op x (op x x)) (op x x)) = (op (op (op x x) x) (op x x)) := congr (congrArg op (Eq.trans step4 step6)) rfl
  have step8 : (op x x) = (op (op (op x x) x) (op x x)) := h (op x x) x x x
  have step9 : (op (op (op x (op x x)) (op x x)) (op x x)) = (op (op x x) (op x x)) := congr (congrArg op (Eq.trans step7 (Eq.symm step8))) rfl
  have step10 : (op (op x x) x) = (op (op (op x (op x x)) (op x x)) (op x x)) := h (op x x) (op x x) x (op x x)
  have step11 : (op (op (op x x) (op x x)) (op x x)) = (op (op (op x x) x) (op x x)) := congr (congrArg op (Eq.trans (Eq.symm step9) (Eq.symm step10))) rfl
  have step12 : (op (op (op (op x x) (op x x)) (op x x)) (op y z)) = (op (op x x) (op y z)) := congr (congrArg op (Eq.trans step11 (Eq.symm step8))) rfl
  have step13 : (op (op x x) (op x x)) = (op (op (op (op x x) (op x x)) (op x x)) (op y z)) := h (op y z) (op x x) (op x x) (op x x)
  have step14 : (op (op (op z y) (op x x)) (op y z)) = (op (op (op x x) (op x x)) (op y z)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step2 (Eq.symm step3)) (Eq.symm step12)) (Eq.symm step13))) rfl
  have step15 : (op y z) = (op (op (op z y) (op x x)) (op y z)) := h (op y z) y z (op x x)
  exact (Eq.trans (Eq.trans step0 (Eq.symm step14)) (Eq.symm step15))
#print axioms c4163_41_prove

theorem c4163_46_prove : (∀ (A : Type) (op : A → A → A), L4163 A op → L46 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op (op (op y x) (op x y)) (op x y)) := h (op x y) x y (op x y)
  have step1 : (op y x) = (op (op (op x y) (op x y)) (op x y)) := h (op x y) y x (op x y)
  have step2 : (op (op y x) (op x y)) = (op (op (op (op x y) (op x y)) (op x y)) (op x y)) := congr (congrArg op step1) rfl
  have step3 : (op y x) = (op (op (op x y) (op z w)) (op x y)) := h (op x y) y x (op z w)
  have step4 : (op (op (op (op x y) (op z w)) (op x y)) (op x y)) = (op (op (op (op x y) (op x y)) (op x y)) (op x y)) := congr (congrArg op (Eq.trans (Eq.symm step3) step1)) rfl
  have step5 : (op (op z w) (op x y)) = (op (op (op (op x y) (op z w)) (op x y)) (op x y)) := h (op x y) (op z w) (op x y) (op x y)
  have step6 : (op (op (op y x) (op x y)) (op x y)) = (op (op (op z w) (op x y)) (op x y)) := congr (congrArg op (Eq.trans (Eq.trans step2 (Eq.symm step4)) (Eq.symm step5))) rfl
  have step7 : (op w z) = (op (op (op z w) (op x y)) (op x y)) := h (op x y) w z (op x y)
  have step8 : (op (op w z) (op x y)) = (op (op x y) (op x y)) := congr (congrArg op (Eq.trans (Eq.trans step7 (Eq.symm step6)) (Eq.symm step0))) rfl
  have step9 : (op (op x y) (op x y)) = (op (op (op (op x y) (op x y)) (op x y)) (op x y)) := h (op x y) (op x y) (op x y) (op x y)
  have step10 : (op (op (op w z) (op x y)) (op x y)) = (op (op (op z w) (op x y)) (op x y)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans step8 step9) (Eq.symm step4)) (Eq.symm step5))) rfl
  have step11 : (op z w) = (op (op (op w z) (op x y)) (op x y)) := h (op x y) z w (op x y)
  exact (Eq.trans (Eq.trans (Eq.trans step0 step6) (Eq.symm step10)) (Eq.symm step11))
#print axioms c4163_46_prove

theorem c46_3696_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3696 A op) := by
  intro A op h x y z
  exact (h (op x z) x x (op y z))
#print axioms c46_3696_prove

theorem c4163_3696_prove : (∀ (A : Type) (op : A → A → A), L4163 A op → L3696 A op) := fun A op h => c46_3696_prove A op (c4163_46_prove A op h)
#print axioms c4163_3696_prove

theorem c46_4059_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4059 A op) := by
  intro A op h u w x y z
  exact (h x x y (op z (op w u)))
#print axioms c46_4059_prove

theorem c4163_4059_prove : (∀ (A : Type) (op : A → A → A), L4163 A op → L4059 A op) := fun A op h => c46_4059_prove A op (c4163_46_prove A op h)
#print axioms c4163_4059_prove

theorem c46_4333_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4333 A op) := by
  intro A op h w x y z
  exact (h (op y w) x (op y x) z)
#print axioms c46_4333_prove

theorem c4163_4333_prove : (∀ (A : Type) (op : A → A → A), L4163 A op → L4333 A op) := fun A op h => c46_4333_prove A op (c4163_46_prove A op h)
#print axioms c4163_4333_prove

theorem c46_3606_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3606 A op) := by
  intro A op h w x y z
  exact (h (op (op y y) w) x y z)
#print axioms c46_3606_prove

theorem c4163_3606_prove : (∀ (A : Type) (op : A → A → A), L4163 A op → L3606 A op) := fun A op h => c46_3606_prove A op (c4163_46_prove A op h)
#print axioms c4163_3606_prove

theorem c4163_445_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4163 A op → L445 A op) := by
  intro claim
  exact (by unfold L445; decide : ¬ L445 Bool m0) (claim Bool m0 (by unfold L4163; decide))
#print axioms c4163_445_disprove

theorem c41_4333_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4333 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x (op y x) z (op y w))
#print axioms c41_4333_prove

theorem c4163_3238_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4163 A op → L3238 A op) := by
  intro claim
  exact (by unfold L3238; decide : ¬ L3238 Bool m0) (claim Bool m0 (by unfold L4163; decide))
#print axioms c4163_3238_disprove

theorem c349_3606_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L3606 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v4)))) (Eq.symm (h (op v2 v0) v3 v4 v0)))
  exact (Eq.symm (derived2 z (op y y) w x y))
#print axioms c349_3606_prove

theorem c4163_808_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4163 A op → L808 A op) := by
  intro claim
  exact (by unfold L808; decide : ¬ L808 Bool m0) (claim Bool m0 (by unfold L4163; decide))
#print axioms c4163_808_disprove

theorem c349_3696_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L3696 A op) := by
  intro A op h x y z
  exact (h z x x (op y z))
#print axioms c349_3696_prove

theorem c349_4059_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L4059 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v4)))) (Eq.symm (h (op v2 v0) v3 v4 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived2 v0 v1 v0 v2 v3))
  exact (derived6 x y (op z (op w u)) x)
#print axioms c349_4059_prove

theorem c41_3606_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3606 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op y y) w))
#print axioms c41_3606_prove

theorem c41_3696_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3696 A op) := by
  intro A op h x y z
  exact (h x (op y z) (op x z))
#print axioms c41_3696_prove

theorem c4163_2245_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4163 A op → L2245 A op) := by
  intro claim
  exact (by unfold L2245; decide : ¬ L2245 Bool m0) (claim Bool m0 (by unfold L4163; decide))
#print axioms c4163_2245_disprove
