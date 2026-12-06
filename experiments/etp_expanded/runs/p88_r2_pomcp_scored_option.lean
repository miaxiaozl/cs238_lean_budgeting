import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L790 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op z w) u)))
def L1412 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) z) z))
def L1803 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op z w) z))
def L2191 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) y) (op w y))
def L2532 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y x) x)) z)
def L2550 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) x)) x)
def L3255 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x (op y x)))
def L3322 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op y (op z y)))
def L4065 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op (op (op x x) x) x)
def L4118 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op (op x x) x) y)
def L4690 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) z) = (op (op w y) u)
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

theorem c3322_1412_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3322 A op → L1412 A op) := by
  intro claim
  exact (by unfold L1412; decide : ¬ L1412 Bool m0) (claim Bool m0 (by unfold L3322; decide))
#print axioms c3322_1412_disprove

theorem c3322_3255_prove : (∀ (A : Type) (op : A → A → A), L3322 A op → L3255 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c3322_3255_prove

theorem c3322_2532_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3322 A op → L2532 A op) := by
  intro claim
  exact (by unfold L2532; decide : ¬ L2532 Bool m0) (claim Bool m0 (by unfold L3322; decide))
#print axioms c3322_2532_disprove

theorem c3322_2191_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3322 A op → L2191 A op) := by
  intro claim
  exact (by unfold L2191; decide : ¬ L2191 Bool m0) (claim Bool m0 (by unfold L3322; decide))
#print axioms c3322_2191_disprove

theorem c3322_1803_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3322 A op → L1803 A op) := by
  intro claim
  exact (by unfold L1803; decide : ¬ L1803 Bool m0) (claim Bool m0 (by unfold L3322; decide))
#print axioms c3322_1803_disprove

theorem c3322_2550_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3322 A op → L2550 A op) := by
  intro claim
  exact (by unfold L2550; decide : ¬ L2550 Bool m0) (claim Bool m0 (by unfold L3322; decide))
#print axioms c3322_2550_disprove

theorem c3322_4118_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3322 A op → L4118 A op) := by
  intro claim
  exact (by unfold L4118; decide : ¬ L4118 Bool m4) (claim Bool m4 (by unfold L3322; decide))
#print axioms c3322_4118_disprove

theorem c3322_4690_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3322 A op → L4690 A op) := by
  intro claim
  exact (by unfold L4690; decide : ¬ L4690 Bool m3) (claim Bool m3 (by unfold L3322; decide))
#print axioms c3322_4690_disprove

theorem c3322_790_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3322 A op → L790 A op) := by
  intro claim
  exact (by unfold L790; decide : ¬ L790 Bool m0) (claim Bool m0 (by unfold L3322; decide))
#print axioms c3322_790_disprove
