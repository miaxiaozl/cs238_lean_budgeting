import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L39 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y x)
def L191 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y y))
def L370 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y z) x)
def L476 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op y (op y x))))
def L1800 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op z z) w))
def L1969 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z x)) (op z w))
def L2010 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op x y))
def L3252 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op (op (op y z) w) u) v)
def L3901 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z y)) x)
def L3909 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op y (op z w)) x)
def L4160 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y x) z) x)
def L4301 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op z (op x z))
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

theorem c476_191_disprove : ¬ (∀ (A : Type) (op : A → A → A), L476 A op → L191 A op) := by
  intro claim
  exact (by unfold L191; decide : ¬ L191 Bool m5) (claim Bool m5 (by unfold L476; decide))
#print axioms c476_191_disprove

theorem c476_4301_disprove : ¬ (∀ (A : Type) (op : A → A → A), L476 A op → L4301 A op) := by
  intro claim
  exact (by unfold L4301; decide : ¬ L4301 Bool m5) (claim Bool m5 (by unfold L476; decide))
#print axioms c476_4301_disprove

theorem c476_3252_disprove : ¬ (∀ (A : Type) (op : A → A → A), L476 A op → L3252 A op) := by
  intro claim
  exact (by unfold L3252; decide : ¬ L3252 Bool m5) (claim Bool m5 (by unfold L476; decide))
#print axioms c476_3252_disprove

theorem c476_1800_disprove : ¬ (∀ (A : Type) (op : A → A → A), L476 A op → L1800 A op) := by
  intro claim
  exact (by unfold L1800; decide : ¬ L1800 Bool m5) (claim Bool m5 (by unfold L476; decide))
#print axioms c476_1800_disprove

theorem c370_3909_prove : (∀ (A : Type) (op : A → A → A), L370 A op → L3909 A op) := by
  intro A op h w x y z
  exact (h x y (op z w))
#print axioms c370_3909_prove

theorem c476_2010_disprove : ¬ (∀ (A : Type) (op : A → A → A), L476 A op → L2010 A op) := by
  intro claim
  exact (by unfold L2010; decide : ¬ L2010 Bool m5) (claim Bool m5 (by unfold L476; decide))
#print axioms c476_2010_disprove

theorem c476_1969_disprove : ¬ (∀ (A : Type) (op : A → A → A), L476 A op → L1969 A op) := by
  intro claim
  exact (by unfold L1969; decide : ¬ L1969 Bool m5) (claim Bool m5 (by unfold L476; decide))
#print axioms c476_1969_disprove

theorem c476_4160_disprove : ¬ (∀ (A : Type) (op : A → A → A), L476 A op → L4160 A op) := by
  intro claim
  exact (by unfold L4160; decide : ¬ L4160 Bool m5) (claim Bool m5 (by unfold L476; decide))
#print axioms c476_4160_disprove

theorem c39_3909_prove : (∀ (A : Type) (op : A → A → A), L39 A op → L3909 A op) := by
  intro A op h w x y z
  exact (h x (op y (op z w)))
#print axioms c39_3909_prove
