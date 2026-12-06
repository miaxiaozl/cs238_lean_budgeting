import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L188 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x z))
def L1241 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op y x) y) x))
def L1577 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op z x)))
def L1813 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w y) z))
def L3822 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z z) (op x w))
def L3915 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op x x)) y)
def L3928 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op y y)) y)
def L3943 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z z)) y)
def L3989 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op x x)) y)
def L4026 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op z y)) x)
def L4315 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op x (op y z))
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

theorem c3943_3822_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3943 A op → L3822 A op) := by
  intro claim
  exact (by unfold L3822; decide : ¬ L3822 Bool m4) (claim Bool m4 (by unfold L3943; decide))
#print axioms c3943_3822_disprove

theorem c3943_3915_prove : (∀ (A : Type) (op : A → A → A), L3943 A op → L3915 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3943_3915_prove

theorem c3943_1241_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3943 A op → L1241 A op) := by
  intro claim
  exact (by unfold L1241; decide : ¬ L1241 Bool m0) (claim Bool m0 (by unfold L3943; decide))
#print axioms c3943_1241_disprove

theorem c3943_4315_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3943 A op → L4315 A op) := by
  intro claim
  exact (by unfold L4315; decide : ¬ L4315 Bool m4) (claim Bool m4 (by unfold L3943; decide))
#print axioms c3943_4315_disprove

theorem c3943_1577_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3943 A op → L1577 A op) := by
  intro claim
  exact (by unfold L1577; decide : ¬ L1577 Bool m0) (claim Bool m0 (by unfold L3943; decide))
#print axioms c3943_1577_disprove

theorem c3943_3928_prove : (∀ (A : Type) (op : A → A → A), L3943 A op → L3928 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c3943_3928_prove

theorem c3943_3989_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3943 A op → L3989 A op) := by
  intro claim
  exact (by unfold L3989; decide : ¬ L3989 Bool m4) (claim Bool m4 (by unfold L3943; decide))
#print axioms c3943_3989_disprove

theorem c3943_1813_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3943 A op → L1813 A op) := by
  intro claim
  exact (by unfold L1813; decide : ¬ L1813 Bool m0) (claim Bool m0 (by unfold L3943; decide))
#print axioms c3943_1813_disprove

theorem c3943_4026_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3943 A op → L4026 A op) := by
  intro claim
  exact (by unfold L4026; decide : ¬ L4026 Bool m4) (claim Bool m4 (by unfold L3943; decide))
#print axioms c3943_4026_disprove

theorem c3943_188_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3943 A op → L188 A op) := by
  intro claim
  exact (by unfold L188; decide : ¬ L188 Bool m0) (claim Bool m0 (by unfold L3943; decide))
#print axioms c3943_188_disprove
