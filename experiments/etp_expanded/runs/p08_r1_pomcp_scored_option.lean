import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L169 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op y x))
def L426 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x (op x x))))
def L541 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x (op y x))))
def L641 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op y x) z)))
def L2090 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y x) x) (op y x))
def L3320 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op y (op y z)))
def L3480 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op x z) w))
def L3961 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op y x)) x)
def L4030 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op z z)) x)
def L4237 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z z) w) x)
def L4407 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op y x) z)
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

theorem c541_4030_disprove : ¬ (∀ (A : Type) (op : A → A → A), L541 A op → L4030 A op) := by
  intro claim
  exact (by unfold L4030; decide : ¬ L4030 Bool m5) (claim Bool m5 (by unfold L541; decide))
#print axioms c541_4030_disprove

theorem c541_3480_disprove : ¬ (∀ (A : Type) (op : A → A → A), L541 A op → L3480 A op) := by
  intro claim
  exact (by unfold L3480; decide : ¬ L3480 Bool m5) (claim Bool m5 (by unfold L541; decide))
#print axioms c541_3480_disprove

theorem c541_426_prove : (∀ (A : Type) (op : A → A → A), L541 A op → L426 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c541_426_prove

theorem c541_641_disprove : ¬ (∀ (A : Type) (op : A → A → A), L541 A op → L641 A op) := by
  intro claim
  exact (by unfold L641; decide : ¬ L641 Bool m5) (claim Bool m5 (by unfold L541; decide))
#print axioms c541_641_disprove

theorem c541_4407_disprove : ¬ (∀ (A : Type) (op : A → A → A), L541 A op → L4407 A op) := by
  intro claim
  exact (by unfold L4407; decide : ¬ L4407 Bool m5) (claim Bool m5 (by unfold L541; decide))
#print axioms c541_4407_disprove

theorem c541_3320_disprove : ¬ (∀ (A : Type) (op : A → A → A), L541 A op → L3320 A op) := by
  intro claim
  exact (by unfold L3320; decide : ¬ L3320 Bool m5) (claim Bool m5 (by unfold L541; decide))
#print axioms c541_3320_disprove

theorem c541_4237_disprove : ¬ (∀ (A : Type) (op : A → A → A), L541 A op → L4237 A op) := by
  intro claim
  exact (by unfold L4237; decide : ¬ L4237 Bool m5) (claim Bool m5 (by unfold L541; decide))
#print axioms c541_4237_disprove

theorem c541_3961_disprove : ¬ (∀ (A : Type) (op : A → A → A), L541 A op → L3961 A op) := by
  intro claim
  exact (by unfold L3961; decide : ¬ L3961 Bool m5) (claim Bool m5 (by unfold L541; decide))
#print axioms c541_3961_disprove

theorem c19_2090_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L2090 A op) := by
  intro A op h x y
  exact (h x (op (op y x) x) y)
#print axioms c19_2090_prove

theorem c169_2090_prove : (∀ (A : Type) (op : A → A → A), L169 A op → L2090 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 (op (op v1 v0) (op v1 v0))) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v1 v0) (op v1 v0)))) (Eq.symm (h v0 v1)))) (Eq.symm (h (op v1 v0) (op v1 v0))))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v1 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1)))) (derived1 v0 v1))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op y x))) (Eq.symm (derived3 x (op y x))))) (congrArg (fun hole => (op (op x x) hole)) (Eq.symm (derived3 x y)))) (Eq.symm (h x x)))))
#print axioms c169_2090_prove
