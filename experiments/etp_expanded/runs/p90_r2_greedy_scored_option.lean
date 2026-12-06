import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L307 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x x))
def L677 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op (op y x) y)))
def L916 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y y) (op x x)))
def L1826 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w u) x))
def L1952 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y z)) (op z w))
def L2825 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w x)) u)
def L3519 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op (op y x) y))
def L3903 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z y)) z)
def L4198 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z x) y) w)
def L4272 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op y (op x x))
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

theorem c3519_1826_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3519 A op → L1826 A op) := by
  intro claim
  exact (by unfold L1826; decide : ¬ L1826 Bool m0) (claim Bool m0 (by unfold L3519; decide))
#print axioms c3519_1826_disprove

theorem c3519_916_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3519 A op → L916 A op) := by
  intro claim
  exact (by unfold L916; decide : ¬ L916 Bool m0) (claim Bool m0 (by unfold L3519; decide))
#print axioms c3519_916_disprove

theorem c3519_4272_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3519 A op → L4272 A op) := by
  intro claim
  exact (by unfold L4272; decide : ¬ L4272 Bool m3) (claim Bool m3 (by unfold L3519; decide))
#print axioms c3519_4272_disprove

theorem c3519_2825_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3519 A op → L2825 A op) := by
  intro claim
  exact (by unfold L2825; decide : ¬ L2825 Bool m0) (claim Bool m0 (by unfold L3519; decide))
#print axioms c3519_2825_disprove

theorem c3519_3903_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3519 A op → L3903 A op) := by
  intro claim
  exact (by unfold L3903; decide : ¬ L3903 Bool m2) (claim Bool m2 (by unfold L3519; decide))
#print axioms c3519_3903_disprove

theorem c3519_4198_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3519 A op → L4198 A op) := by
  intro claim
  exact (by unfold L4198; decide : ¬ L4198 Bool m2) (claim Bool m2 (by unfold L3519; decide))
#print axioms c3519_4198_disprove

theorem c3519_1952_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3519 A op → L1952 A op) := by
  intro claim
  exact (by unfold L1952; decide : ¬ L1952 Bool m0) (claim Bool m0 (by unfold L3519; decide))
#print axioms c3519_1952_disprove

theorem c3519_677_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3519 A op → L677 A op) := by
  intro claim
  exact (by unfold L677; decide : ¬ L677 Bool m0) (claim Bool m0 (by unfold L3519; decide))
#print axioms c3519_677_disprove
