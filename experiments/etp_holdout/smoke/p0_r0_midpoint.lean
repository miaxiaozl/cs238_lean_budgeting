import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L15 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x z))
def L831 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op x y) (op z w)))
def L1653 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op x z) w))
def L3966 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op y y)) z)
def L4144 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op x z) y) w)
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

theorem c4144_1653_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4144 A op → L1653 A op) := by
  intro claim
  exact (by unfold L1653; decide : ¬ L1653 Bool m0) (claim Bool m0 (by unfold L4144; decide))
#print axioms c4144_1653_disprove

theorem c4_831_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L831 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (Eq.symm (h x (op (op x y) (op z w)))))))
#print axioms c4_831_prove

theorem c7_1653_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1653 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w w)) (Eq.symm (Eq.trans rfl (h (op (op x y) (op (op x z) w)) w w))))
#print axioms c7_1653_prove

theorem c3966_15_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3966 A op → L15 A op) := by
  intro claim
  exact (by unfold L15; decide : ¬ L15 Bool m0) (claim Bool m0 (by unfold L3966; decide))
#print axioms c3966_15_disprove

theorem c4144_831_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4144 A op → L831 A op) := by
  intro claim
  exact (by unfold L831; decide : ¬ L831 Bool m0) (claim Bool m0 (by unfold L4144; decide))
#print axioms c4144_831_disprove

theorem c4_1653_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1653 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x y)) (Eq.symm (Eq.trans rfl (Eq.symm (h (op x y) (op (op x z) w))))))
#print axioms c4_1653_prove

theorem c3966_1653_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3966 A op → L1653 A op) := by
  intro claim
  exact (by unfold L1653; decide : ¬ L1653 Bool m0) (claim Bool m0 (by unfold L3966; decide))
#print axioms c3966_1653_disprove

theorem c7_831_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L831 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w w)) (Eq.symm (Eq.trans rfl (h (op x (op (op x y) (op z w))) w w))))
#print axioms c7_831_prove

theorem c7_15_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L15 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op y (op x z)) x x))))
#print axioms c7_15_prove

theorem c3966_831_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3966 A op → L831 A op) := by
  intro claim
  exact (by unfold L831; decide : ¬ L831 Bool m0) (claim Bool m0 (by unfold L3966; decide))
#print axioms c3966_831_disprove

theorem c4144_15_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4144 A op → L15 A op) := by
  intro claim
  exact (by unfold L15; decide : ¬ L15 Bool m0) (claim Bool m0 (by unfold L4144; decide))
#print axioms c4144_15_disprove
