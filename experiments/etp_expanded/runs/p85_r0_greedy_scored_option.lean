import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L154 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y y))
def L212 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) y)
def L610 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op u z))))
def L1182 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op z x)) z))
def L1200 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w x)) w))
def L1784 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op y w) x))
def L1799 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op z z) z))
def L2246 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x (op y y))) x)
def L2653 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) (op y y)) y)
def L2744 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op y x)) y)
def L3151 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) y) x) z)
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

theorem c2653_1799_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2653 A op → L1799 A op) := by
  intro claim
  exact (by unfold L1799; decide : ¬ L1799 Bool m12) (claim Bool m12 (by unfold L2653; decide))
#print axioms c2653_1799_disprove

theorem c2653_1182_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2653 A op → L1182 A op) := by
  intro claim
  exact (by unfold L1182; decide : ¬ L1182 Bool m12) (claim Bool m12 (by unfold L2653; decide))
#print axioms c2653_1182_disprove

theorem c2653_2744_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2653 A op → L2744 A op) := by
  intro claim
  exact (by unfold L2744; decide : ¬ L2744 Bool m12) (claim Bool m12 (by unfold L2653; decide))
#print axioms c2653_2744_disprove

theorem c2653_1784_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2653 A op → L1784 A op) := by
  intro claim
  exact (by unfold L1784; decide : ¬ L1784 Bool m12) (claim Bool m12 (by unfold L2653; decide))
#print axioms c2653_1784_disprove

theorem c2653_610_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2653 A op → L610 A op) := by
  intro claim
  exact (by unfold L610; decide : ¬ L610 Bool m12) (claim Bool m12 (by unfold L2653; decide))
#print axioms c2653_610_disprove

theorem c2653_3151_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2653 A op → L3151 A op) := by
  intro claim
  exact (by unfold L3151; decide : ¬ L3151 Bool m12) (claim Bool m12 (by unfold L2653; decide))
#print axioms c2653_3151_disprove

theorem c2653_1200_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2653 A op → L1200 A op) := by
  intro claim
  exact (by unfold L1200; decide : ¬ L1200 Bool m12) (claim Bool m12 (by unfold L2653; decide))
#print axioms c2653_1200_disprove

theorem c24_2246_prove : (∀ (A : Type) (op : A → A → A), L24 A op → L2246 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op v0 v0))))) (Eq.symm (h (op v0 v0) v1)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (derived1 x (op x (op y y))))) (Eq.symm (h x x)))))
#print axioms c24_2246_prove

theorem c154_2246_prove : (∀ (A : Type) (op : A → A → A), L154 A op → L2246 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 v1)))) (Eq.symm (h v0 (op v1 v1))))
  have derived2 : ∀ v0 v1 : A, (op v0 (op v1 v1)) = (op v0 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v1))) (Eq.symm (h v0 v0)))) (Eq.symm (h (op v0 v0) v1)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op x hole) x)) (derived2 x y))) (congrArg (fun hole => (op hole x)) (derived2 x x))) (derived1 x x))))
#print axioms c154_2246_prove
