import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L9 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x y))
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L155 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y z))
def L1844 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x y)) (op z y))
def L2654 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) (op y y)) z)
def L2967 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y z)) z) w)
def L3166 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) z) y) w)
def L3295 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op z (op y w)))
def L3898 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z x)) y)
def L4031 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op z z)) y)
def L4095 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y y) y) z)
def L4680 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op y z) w)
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

theorem c2654_3898_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2654 A op → L3898 A op) := by
  intro claim
  exact (by unfold L3898; decide : ¬ L3898 Bool m12) (claim Bool m12 (by unfold L2654; decide))
#print axioms c2654_3898_disprove

theorem c2654_4031_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2654 A op → L4031 A op) := by
  intro claim
  exact (by unfold L4031; decide : ¬ L4031 Bool m12) (claim Bool m12 (by unfold L2654; decide))
#print axioms c2654_4031_disprove

theorem c2654_3166_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2654 A op → L3166 A op) := by
  intro claim
  exact (by unfold L3166; decide : ¬ L3166 Bool m12) (claim Bool m12 (by unfold L2654; decide))
#print axioms c2654_3166_disprove

theorem c2654_4095_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2654 A op → L4095 A op) := by
  intro claim
  exact (by unfold L4095; decide : ¬ L4095 Bool m12) (claim Bool m12 (by unfold L2654; decide))
#print axioms c2654_4095_disprove

theorem c2654_4680_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2654 A op → L4680 A op) := by
  intro claim
  exact (by unfold L4680; decide : ¬ L4680 Bool m12) (claim Bool m12 (by unfold L2654; decide))
#print axioms c2654_4680_disprove

theorem c2654_3295_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2654 A op → L3295 A op) := by
  intro claim
  exact (by unfold L3295; decide : ¬ L3295 Bool m12) (claim Bool m12 (by unfold L2654; decide))
#print axioms c2654_3295_disprove

theorem c2654_2967_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2654 A op → L2967 A op) := by
  intro claim
  exact (by unfold L2967; decide : ¬ L2967 Bool m12) (claim Bool m12 (by unfold L2654; decide))
#print axioms c2654_2967_disprove

theorem c12_1844_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L1844 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x (op x y)) z y))) (Eq.symm (h x x y)))))
#print axioms c12_1844_prove

theorem c155_1844_prove : (∀ (A : Type) (op : A → A → A), L155 A op → L1844 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = (op v0 v0) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h (op v0 v0) v1 v2)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op z y))) (derived2 x x y))) (Eq.symm (h x z y)))))
#print axioms c155_1844_prove
