import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L231 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y y)) x)
def L841 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y x) (op z w)))
def L1615 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op z z)))
def L1872 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) (op y y))
def L2714 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op y z)) z)
def L3253 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x (op x x)))
def L3304 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x x) = (op y (op z (op w u)))
def L3306 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op x (op x y)))
def L3765 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) (op z y))
def L4621 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) y) = (op (op z y) w)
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

theorem c3306_3253_prove : (∀ (A : Type) (op : A → A → A), L3306 A op → L3253 A op) := by
  intro A op h x
  exact (h x x)
#print axioms c3306_3253_prove

theorem c3306_841_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3306 A op → L841 A op) := by
  intro claim
  exact (by unfold L841; decide : ¬ L841 Bool m0) (claim Bool m0 (by unfold L3306; decide))
#print axioms c3306_841_disprove

theorem c3306_1615_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3306 A op → L1615 A op) := by
  intro claim
  exact (by unfold L1615; decide : ¬ L1615 Bool m0) (claim Bool m0 (by unfold L3306; decide))
#print axioms c3306_1615_disprove

theorem c3306_3765_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3306 A op → L3765 A op) := by
  intro claim
  exact (by unfold L3765; decide : ¬ L3765 Bool m1) (claim Bool m1 (by unfold L3306; decide))
#print axioms c3306_3765_disprove

theorem c3306_1872_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3306 A op → L1872 A op) := by
  intro claim
  exact (by unfold L1872; decide : ¬ L1872 Bool m0) (claim Bool m0 (by unfold L3306; decide))
#print axioms c3306_1872_disprove

theorem c3306_2714_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3306 A op → L2714 A op) := by
  intro claim
  exact (by unfold L2714; decide : ¬ L2714 Bool m0) (claim Bool m0 (by unfold L3306; decide))
#print axioms c3306_2714_disprove

theorem c3306_3304_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3306 A op → L3304 A op) := by
  intro claim
  exact (by unfold L3304; decide : ¬ L3304 Bool m1) (claim Bool m1 (by unfold L3306; decide))
#print axioms c3306_3304_disprove

theorem c3306_231_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3306 A op → L231 A op) := by
  intro claim
  exact (by unfold L231; decide : ¬ L231 Bool m0) (claim Bool m0 (by unfold L3306; decide))
#print axioms c3306_231_disprove

theorem c3306_4621_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3306 A op → L4621 A op) := by
  intro claim
  exact (by unfold L4621; decide : ¬ L4621 Bool m1) (claim Bool m1 (by unfold L3306; decide))
#print axioms c3306_4621_disprove
