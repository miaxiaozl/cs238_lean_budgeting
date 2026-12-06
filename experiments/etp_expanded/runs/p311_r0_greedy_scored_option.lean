import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L9 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x y))
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L316 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op y y))
def L377 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) x)
def L1109 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op x x)) x))
def L1620 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op w z)))
def L1887 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x x)) (op y x))
def L2167 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) (op y z))
def L2664 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op x y)) z)
def L3424 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z (op z w)))
def L3885 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op x z)) z)
def L4398 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x y)) = (op (op x y) x)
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

theorem c2664_316_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2664 A op → L316 A op) := by
  intro claim
  exact (by unfold L316; decide : ¬ L316 Bool m12) (claim Bool m12 (by unfold L2664; decide))
#print axioms c2664_316_disprove

theorem c2664_1109_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2664 A op → L1109 A op) := by
  intro claim
  exact (by unfold L1109; decide : ¬ L1109 Bool m12) (claim Bool m12 (by unfold L2664; decide))
#print axioms c2664_1109_disprove

theorem c2664_1887_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2664 A op → L1887 A op) := by
  intro claim
  exact (by unfold L1887; decide : ¬ L1887 Bool m12) (claim Bool m12 (by unfold L2664; decide))
#print axioms c2664_1887_disprove

theorem c2664_2167_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2664 A op → L2167 A op) := by
  intro claim
  exact (by unfold L2167; decide : ¬ L2167 Bool m12) (claim Bool m12 (by unfold L2664; decide))
#print axioms c2664_2167_disprove

theorem c2664_3424_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2664 A op → L3424 A op) := by
  intro claim
  exact (by unfold L3424; decide : ¬ L3424 Bool m12) (claim Bool m12 (by unfold L2664; decide))
#print axioms c2664_3424_disprove

theorem c2664_1620_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2664 A op → L1620 A op) := by
  intro claim
  exact (by unfold L1620; decide : ¬ L1620 Bool m12) (claim Bool m12 (by unfold L2664; decide))
#print axioms c2664_1620_disprove

theorem c2664_3885_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2664 A op → L3885 A op) := by
  intro claim
  exact (by unfold L3885; decide : ¬ L3885 Bool m12) (claim Bool m12 (by unfold L2664; decide))
#print axioms c2664_3885_disprove

theorem c12_4398_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L4398 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x y))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (derived1 x y))) (derived1 x x))))
#print axioms c12_4398_prove
