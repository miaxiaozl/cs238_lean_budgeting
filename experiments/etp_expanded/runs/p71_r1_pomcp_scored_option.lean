import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L396 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) z)
def L587 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op z (op w u))))
def L2130 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) x) (op z x))
def L2577 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) z)) z)
def L3233 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) y) y)
def L3458 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op x y) x))
def L3627 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op z z) w))
def L4002 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op x w)) z)
def L4244 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) x) z)
def L4663 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op z x) y)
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

theorem c2577_396_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L396 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op (op v1 v2) v1))))) (Eq.symm (h v2 (op v0 (op (op (op (op v1 v2) v1) v0) (op (op v1 v2) v1))) v1)))
  exact (derived1 x y (op (op z x) z))
#print axioms c2577_396_prove

theorem c396_4663_prove : (∀ (A : Type) (op : A → A → A), L396 A op → L4663 A op) := by
  intro A op h x y z
  have step0 : (op z x) = (op (op x z) x) := h z x x
  have step1 : (op x z) = (op (op x x) x) := h x z x
  have step2 : (op x x) = (op (op x x) x) := h x x x
  have step3 : (op (op x z) x) = (op (op x x) x) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step4 : (op x y) = (op (op x x) x) := h x y x
  have step5 : (op (op z x) y) = (op (op x y) y) := congr (congrArg op (Eq.trans (Eq.trans step0 step3) (Eq.symm step4))) rfl
  exact (Eq.symm step5)
#print axioms c396_4663_prove

theorem c2577_4663_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L4663 A op) := fun A op h => c396_4663_prove A op (c2577_396_prove A op h)
#print axioms c2577_4663_prove

theorem c396_3458_prove : (∀ (A : Type) (op : A → A → A), L396 A op → L3458 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  exact (derived1 x x (op (op x y) x))
#print axioms c396_3458_prove

theorem c2577_3458_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L3458 A op) := fun A op h => c396_3458_prove A op (c2577_396_prove A op h)
#print axioms c2577_3458_prove

theorem c396_3627_prove : (∀ (A : Type) (op : A → A → A), L396 A op → L3627 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op (op w x) w) := h x y w
  have step1 : (op w x) = (op (op w w) w) := h w x w
  have step2 : (op w z) = (op (op w w) w) := h w z w
  have step3 : (op (op w x) w) = (op (op w z) w) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step4 : (op z (op (op z z) w)) = (op (op w z) w) := h z (op (op z z) w) w
  exact (Eq.trans (Eq.trans step0 step3) (Eq.symm step4))
#print axioms c396_3627_prove

theorem c2577_3627_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L3627 A op) := fun A op h => c396_3627_prove A op (c2577_396_prove A op h)
#print axioms c2577_3627_prove

theorem c396_4002_prove : (∀ (A : Type) (op : A → A → A), L396 A op → L4002 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v0) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v0)) (derived1 v0 v2 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived7 z (op x w) x y))
#print axioms c396_4002_prove

theorem c2577_4002_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L4002 A op) := fun A op h => c396_4002_prove A op (c2577_396_prove A op h)
#print axioms c2577_4002_prove

theorem c396_4244_prove : (∀ (A : Type) (op : A → A → A), L396 A op → L4244 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op (op v2 v0) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op v2 v0) v2 v3))
  exact (derived6 x y (op z w) z)
#print axioms c396_4244_prove

theorem c2577_4244_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L4244 A op) := fun A op h => c396_4244_prove A op (c2577_396_prove A op h)
#print axioms c2577_4244_prove

theorem c2577_3233_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L3233 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op (op v1 v2) v1))))) (Eq.symm (h v2 (op v0 (op (op (op (op v1 v2) v1) v0) (op (op v1 v2) v1))) v1)))
  exact (Eq.symm (derived1 (op (op (op y z) w) y) y x))
#print axioms c2577_3233_prove

theorem c2577_2_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L2 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op (op v1 v2) v1))))) (Eq.symm (h v2 (op v0 (op (op (op (op v1 v2) v1) v0) (op (op v1 v2) v1))) v1)))
  have derived3 : ∀ v0 v1 : A, v0 = v1 := fun v0 v1 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0))) (derived1 (op v0 (op (op v0 v0) v0)) v0 v1))
  exact (derived3 x y)
#print axioms c2577_2_prove

theorem c2_2130_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2130 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2130_prove

theorem c2577_2130_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L2130 A op) := fun A op h => c2_2130_prove A op (c2577_2_prove A op h)
#print axioms c2577_2130_prove

theorem c2_587_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L587 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_587_prove

theorem c2577_587_prove : (∀ (A : Type) (op : A → A → A), L2577 A op → L587 A op) := fun A op h => c2_587_prove A op (c2577_2_prove A op h)
#print axioms c2577_587_prove
