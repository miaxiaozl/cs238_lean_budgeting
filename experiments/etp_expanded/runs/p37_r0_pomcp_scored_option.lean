import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L40 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y y)
def L67 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op y z)))
def L471 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op x (op z z))))
def L1959 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z x)) (op x y))
def L2129 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) x) (op y z))
def L2157 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) z) (op w y))
def L2671 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op y x)) z)
def L2932 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op x z)) w) y)
def L3685 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y y) (op x y))
def L3951 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op x x)) x)
def L3973 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y (op z x)) z)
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

theorem c3973_2671_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3973 A op → L2671 A op) := by
  intro claim
  exact (by unfold L2671; decide : ¬ L2671 Bool m0) (claim Bool m0 (by unfold L3973; decide))
#print axioms c3973_2671_disprove

theorem c3973_3951_prove : (∀ (A : Type) (op : A → A → A), L3973 A op → L3951 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3973_3951_prove

theorem c3973_3685_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3973 A op → L3685 A op) := by
  intro claim
  exact (by unfold L3685; decide : ¬ L3685 Bool m6) (claim Bool m6 (by unfold L3973; decide))
#print axioms c3973_3685_disprove

theorem c3973_2932_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3973 A op → L2932 A op) := by
  intro claim
  exact (by unfold L2932; decide : ¬ L2932 Bool m0) (claim Bool m0 (by unfold L3973; decide))
#print axioms c3973_2932_disprove

theorem c3973_67_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3973 A op → L67 A op) := by
  intro claim
  exact (by unfold L67; decide : ¬ L67 Bool m0) (claim Bool m0 (by unfold L3973; decide))
#print axioms c3973_67_disprove

theorem c3973_2129_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3973 A op → L2129 A op) := by
  intro claim
  exact (by unfold L2129; decide : ¬ L2129 Bool m0) (claim Bool m0 (by unfold L3973; decide))
#print axioms c3973_2129_disprove

theorem c3973_2157_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3973 A op → L2157 A op) := by
  intro claim
  exact (by unfold L2157; decide : ¬ L2157 Bool m0) (claim Bool m0 (by unfold L3973; decide))
#print axioms c3973_2157_disprove

theorem c3973_471_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3973 A op → L471 A op) := by
  intro claim
  exact (by unfold L471; decide : ¬ L471 Bool m0) (claim Bool m0 (by unfold L3973; decide))
#print axioms c3973_471_disprove

theorem c3973_1959_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3973 A op → L1959 A op) := by
  intro claim
  exact (by unfold L1959; decide : ¬ L1959 Bool m0) (claim Bool m0 (by unfold L3973; decide))
#print axioms c3973_1959_disprove
