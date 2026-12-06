import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L39 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y x)
def L194 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z x))
def L370 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) x)
def L670 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op (op x y) y)))
def L1824 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w w) w))
def L2144 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) (op x x))
def L3526 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op y z) z))
def L3612 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op y w) y))
def L3893 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op y z)) x)
def L4029 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op z y)) w)
def L4075 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op x y) y) z)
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

theorem c19_3893_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L3893 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h (op v2 v1) v0 v0)))
  exact (derived1 x x (op y (op y z)))
#print axioms c19_3893_prove

theorem c194_1824_disprove : ¬ (∀ (A : Type) (op : A → A → A), L194 A op → L1824 A op) := by
  intro claim
  exact (by unfold L1824; decide : ¬ L1824 Bool m5) (claim Bool m5 (by unfold L194; decide))
#print axioms c194_1824_disprove

theorem c194_670_disprove : ¬ (∀ (A : Type) (op : A → A → A), L194 A op → L670 A op) := by
  intro claim
  exact (by unfold L670; decide : ¬ L670 Bool m5) (claim Bool m5 (by unfold L194; decide))
#print axioms c194_670_disprove

theorem c194_4075_disprove : ¬ (∀ (A : Type) (op : A → A → A), L194 A op → L4075 A op) := by
  intro claim
  exact (by unfold L4075; decide : ¬ L4075 Bool m5) (claim Bool m5 (by unfold L194; decide))
#print axioms c194_4075_disprove

theorem c194_3526_disprove : ¬ (∀ (A : Type) (op : A → A → A), L194 A op → L3526 A op) := by
  intro claim
  exact (by unfold L3526; decide : ¬ L3526 Bool m5) (claim Bool m5 (by unfold L194; decide))
#print axioms c194_3526_disprove

theorem c194_3612_disprove : ¬ (∀ (A : Type) (op : A → A → A), L194 A op → L3612 A op) := by
  intro claim
  exact (by unfold L3612; decide : ¬ L3612 Bool m5) (claim Bool m5 (by unfold L194; decide))
#print axioms c194_3612_disprove

theorem c194_4029_disprove : ¬ (∀ (A : Type) (op : A → A → A), L194 A op → L4029 A op) := by
  intro claim
  exact (by unfold L4029; decide : ¬ L4029 Bool m5) (claim Bool m5 (by unfold L194; decide))
#print axioms c194_4029_disprove

theorem c19_2144_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L2144 A op) := by
  intro A op h x y z
  exact (h x (op (op y y) z) x)
#print axioms c19_2144_prove

theorem c370_3893_prove : (∀ (A : Type) (op : A → A → A), L370 A op → L3893 A op) := by
  intro A op h x y z
  exact (h x y (op y z))
#print axioms c370_3893_prove

theorem c39_3893_prove : (∀ (A : Type) (op : A → A → A), L39 A op → L3893 A op) := by
  intro A op h x y z
  exact (h x (op y (op y z)))
#print axioms c39_3893_prove
