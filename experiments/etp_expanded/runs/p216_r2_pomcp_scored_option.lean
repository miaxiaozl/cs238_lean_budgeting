import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L502 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op x (op x z))))
def L707 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op x y) y)))
def L1201 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z (op w x)) u))
def L1918 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x z)) (op w z))
def L3055 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op x x) y) x) x)
def L3060 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x x) y) y) z)
def L3062 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x x) y) z) y)
def L3064 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x x) y) z) w)
def L3085 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) z) x) x)
def L3280 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op y (op x z)))
def L3442 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op z z)))
def L4219 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z y) z) w)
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

theorem c3064_3055_prove : (∀ (A : Type) (op : A → A → A), L3064 A op → L3055 A op) := by
  intro A op h x y
  exact (h x x y x)
#print axioms c3064_3055_prove

theorem c3064_3062_prove : (∀ (A : Type) (op : A → A → A), L3064 A op → L3062 A op) := by
  intro A op h x y z
  exact (h y x y z)
#print axioms c3064_3062_prove

theorem c3064_3060_prove : (∀ (A : Type) (op : A → A → A), L3064 A op → L3060 A op) := by
  intro A op h x y z
  exact (h z x y y)
#print axioms c3064_3060_prove

theorem c3064_4219_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3064 A op → L4219 A op) := by
  intro claim
  exact (by unfold L4219; decide : ¬ L4219 Bool m3) (claim Bool m3 (by unfold L3064; decide))
#print axioms c3064_4219_disprove

theorem c3064_502_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3064 A op → L502 A op) := by
  intro claim
  exact (by unfold L502; decide : ¬ L502 Bool m3) (claim Bool m3 (by unfold L3064; decide))
#print axioms c3064_502_disprove

theorem c3064_1201_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3064 A op → L1201 A op) := by
  intro claim
  exact (by unfold L1201; decide : ¬ L1201 Bool m3) (claim Bool m3 (by unfold L3064; decide))
#print axioms c3064_1201_disprove

theorem c3064_3085_prove : (∀ (A : Type) (op : A → A → A), L3064 A op → L3085 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 (op v0 v0) v0)))) (Eq.symm (h v1 (op v0 v0) v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op (op hole z) x) x)) (derived1 x y))) (Eq.symm (h x x z x)))))
#print axioms c3064_3085_prove

theorem c3064_707_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3064 A op → L707 A op) := by
  intro claim
  exact (by unfold L707; decide : ¬ L707 Bool m3) (claim Bool m3 (by unfold L3064; decide))
#print axioms c3064_707_disprove

theorem c3064_3442_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3064 A op → L3442 A op) := by
  intro claim
  exact (by unfold L3442; decide : ¬ L3442 Bool m3) (claim Bool m3 (by unfold L3064; decide))
#print axioms c3064_3442_disprove

theorem c3064_3280_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3064 A op → L3280 A op) := by
  intro claim
  exact (by unfold L3280; decide : ¬ L3280 Bool m3) (claim Bool m3 (by unfold L3064; decide))
#print axioms c3064_3280_disprove

theorem c3064_1918_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3064 A op → L1918 A op) := by
  intro claim
  exact (by unfold L1918; decide : ¬ L1918 Bool m3) (claim Bool m3 (by unfold L3064; decide))
#print axioms c3064_1918_disprove
