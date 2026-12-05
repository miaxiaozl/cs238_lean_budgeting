import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L4589 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) x) = (op (op y x) z)
def L4607 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op y x) z)
def L4632 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op x z) y)
def L4669 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) y) = (op (op z w) y)
def L4693 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) z) = (op (op w u) z)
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

theorem c4632_4607_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4632 A op → L4607 A op) := by
  intro claim
  exact (by unfold L4607; decide : ¬ L4607 Bool m3) (claim Bool m3 (by unfold L4632; decide))
#print axioms c4632_4607_disprove

theorem c4669_4589_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4669 A op → L4589 A op) := by
  intro claim
  exact (by unfold L4589; decide : ¬ L4589 Bool m5) (claim Bool m5 (by unfold L4669; decide))
#print axioms c4669_4589_disprove

theorem c4669_4693_prove : (∀ (A : Type) (op : A → A → A), L4669 A op → L4693 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op (op v0 v1) v2) = (op (op v3 v4) v2) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (h v1 v0 v2 v0)) (h v4 v0 v2 v3))
  exact (derived2 x y z w u)
#print axioms c4669_4693_prove

theorem c34_4693_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L4693 A op) := by
  intro A op h u w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h z x y))) (Eq.symm (Eq.trans rfl (Eq.symm (h z w u)))))
#print axioms c34_4693_prove

theorem c4632_4589_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4632 A op → L4589 A op) := by
  intro claim
  exact (by unfold L4589; decide : ¬ L4589 Bool m3) (claim Bool m3 (by unfold L4632; decide))
#print axioms c4632_4589_disprove

theorem c4669_4607_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4669 A op → L4607 A op) := by
  intro claim
  exact (by unfold L4607; decide : ¬ L4607 Bool m5) (claim Bool m5 (by unfold L4669; decide))
#print axioms c4669_4607_disprove

theorem c4632_4693_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4632 A op → L4693 A op) := by
  intro claim
  exact (by unfold L4693; decide : ¬ L4693 Bool m3) (claim Bool m3 (by unfold L4632; decide))
#print axioms c4632_4693_disprove
