import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L10 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y x))
def L101 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x y) x))
def L422 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op y (op z x))))
def L837 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y x) (op y z)))
def L986 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) (op z y)))
def L1041 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op x z)) x))
def L1044 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y (op x z)) w))
def L1414 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) z) u))
def L1996 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op y x))
def L2446 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x y) x)) x)
def L2519 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x z) y)) z)
def L2945 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y x)) z) w)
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

theorem c422_837_disprove : ¬ (∀ (A : Type) (op : A → A → A), L422 A op → L837 A op) := by
  intro claim
  exact (by unfold L837; decide : ¬ L837 Bool m5) (claim Bool m5 (by unfold L422; decide))
#print axioms c422_837_disprove

theorem c422_2446_disprove : ¬ (∀ (A : Type) (op : A → A → A), L422 A op → L2446 A op) := by
  intro claim
  exact (by unfold L2446; decide : ¬ L2446 Bool m5) (claim Bool m5 (by unfold L422; decide))
#print axioms c422_2446_disprove

theorem c422_1996_disprove : ¬ (∀ (A : Type) (op : A → A → A), L422 A op → L1996 A op) := by
  intro claim
  exact (by unfold L1996; decide : ¬ L1996 Bool m12) (claim Bool m12 (by unfold L422; decide))
#print axioms c422_1996_disprove

theorem c422_986_disprove : ¬ (∀ (A : Type) (op : A → A → A), L422 A op → L986 A op) := by
  intro claim
  exact (by unfold L986; decide : ¬ L986 Bool m5) (claim Bool m5 (by unfold L422; decide))
#print axioms c422_986_disprove

theorem c422_2519_disprove : ¬ (∀ (A : Type) (op : A → A → A), L422 A op → L2519 A op) := by
  intro claim
  exact (by unfold L2519; decide : ¬ L2519 Bool m5) (claim Bool m5 (by unfold L422; decide))
#print axioms c422_2519_disprove

theorem c422_2945_disprove : ¬ (∀ (A : Type) (op : A → A → A), L422 A op → L2945 A op) := by
  intro claim
  exact (by unfold L2945; decide : ¬ L2945 Bool m5) (claim Bool m5 (by unfold L422; decide))
#print axioms c422_2945_disprove

theorem c422_1044_disprove : ¬ (∀ (A : Type) (op : A → A → A), L422 A op → L1044 A op) := by
  intro claim
  exact (by unfold L1044; decide : ¬ L1044 Bool m5) (claim Bool m5 (by unfold L422; decide))
#print axioms c422_1044_disprove

theorem c422_1414_disprove : ¬ (∀ (A : Type) (op : A → A → A), L422 A op → L1414 A op) := by
  intro claim
  exact (by unfold L1414; decide : ¬ L1414 Bool m5) (claim Bool m5 (by unfold L422; decide))
#print axioms c422_1414_disprove
