import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L288 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) z)
def L2073 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op x y) z) (op x w))
def L2132 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) x) (op z z))
def L3149 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) y) x) x)
def L3170 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) z) z) w)
def L4172 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y y) z) z)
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

theorem c3170_4172_prove : (∀ (A : Type) (op : A → A → A), L3170 A op → L4172 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x (op x y) x x)) (Eq.symm (Eq.trans rfl (h x (op (op (op y y) z) z) x x))))
#print axioms c3170_4172_prove

theorem c7_2132_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L2132 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op (op y y) x) (op z z)) x x))))
#print axioms c7_2132_prove

theorem c288_2132_prove : (∀ (A : Type) (op : A → A → A), L288 A op → L2132 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op (op y y) x) (op z z)) x x))))
#print axioms c288_2132_prove

theorem c3170_3149_prove : (∀ (A : Type) (op : A → A → A), L3170 A op → L3149 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x x)) (Eq.symm (Eq.trans rfl (h x (op (op (op (op y y) y) x) x) x x))))
#print axioms c3170_3149_prove

theorem c288_4172_prove : (∀ (A : Type) (op : A → A → A), L288 A op → L4172 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h (op x y) y z)) (Eq.symm rfl))
#print axioms c288_4172_prove

theorem c2073_3149_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2073 A op → L3149 A op) := by
  intro claim
  exact (by unfold L3149; decide : ¬ L3149 Bool m12) (claim Bool m12 (by unfold L2073; decide))
#print axioms c2073_3149_disprove

theorem c3170_288_prove : (∀ (A : Type) (op : A → A → A), L3170 A op → L288 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x x)) (Eq.symm (Eq.trans rfl (h x (op (op (op y y) z) z) x x))))
#print axioms c3170_288_prove

theorem c3170_2132_prove : (∀ (A : Type) (op : A → A → A), L3170 A op → L2132 A op) := fun A op h => c288_2132_prove A op (c3170_288_prove A op h)
#print axioms c3170_2132_prove

theorem c2073_4172_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2073 A op → L4172 A op) := by
  intro claim
  exact (by unfold L4172; decide : ¬ L4172 Bool m12) (claim Bool m12 (by unfold L2073; decide))
#print axioms c2073_4172_disprove

theorem c7_4172_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4172 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h (op x y) x x)) (Eq.symm (Eq.trans rfl (h (op (op (op y y) z) z) x x))))
#print axioms c7_4172_prove

theorem c7_3149_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3149 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op (op (op y y) y) x) x) x x))))
#print axioms c7_3149_prove

theorem c288_3149_prove : (∀ (A : Type) (op : A → A → A), L288 A op → L3149 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op (op (op y y) y) x) x) x x))))
#print axioms c288_3149_prove

theorem c2073_2132_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2073 A op → L2132 A op) := by
  intro claim
  exact (by unfold L2132; decide : ¬ L2132 Bool m12) (claim Bool m12 (by unfold L2073; decide))
#print axioms c2073_2132_disprove
