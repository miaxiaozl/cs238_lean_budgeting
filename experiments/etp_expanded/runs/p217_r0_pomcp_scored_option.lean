import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L16 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y x))
def L45 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z y)
def L117 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x y) x))
def L715 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op y x) z)))
def L2418 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w x))) w)
def L3163 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) z) y) x)
def L4067 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op x x) y) x)
def L4122 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x x) y) z)
def L4124 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x x) z) y)
def L4384 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op (op x y) z)
def L4425 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op z z) z)
def L4441 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op (op x z) w)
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

theorem c117_4122_disprove : ¬ (∀ (A : Type) (op : A → A → A), L117 A op → L4122 A op) := by
  intro claim
  exact (by unfold L4122; decide : ¬ L4122 Bool m5) (claim Bool m5 (by unfold L117; decide))
#print axioms c117_4122_disprove

theorem c117_4425_disprove : ¬ (∀ (A : Type) (op : A → A → A), L117 A op → L4425 A op) := by
  intro claim
  exact (by unfold L4425; decide : ¬ L4425 Bool m5) (claim Bool m5 (by unfold L117; decide))
#print axioms c117_4425_disprove

theorem c117_3163_disprove : ¬ (∀ (A : Type) (op : A → A → A), L117 A op → L3163 A op) := by
  intro claim
  exact (by unfold L3163; decide : ¬ L3163 Bool m5) (claim Bool m5 (by unfold L117; decide))
#print axioms c117_3163_disprove

theorem c117_4384_disprove : ¬ (∀ (A : Type) (op : A → A → A), L117 A op → L4384 A op) := by
  intro claim
  exact (by unfold L4384; decide : ¬ L4384 Bool m5) (claim Bool m5 (by unfold L117; decide))
#print axioms c117_4384_disprove

theorem c117_2418_disprove : ¬ (∀ (A : Type) (op : A → A → A), L117 A op → L2418 A op) := by
  intro claim
  exact (by unfold L2418; decide : ¬ L2418 Bool m5) (claim Bool m5 (by unfold L117; decide))
#print axioms c117_2418_disprove

theorem c117_715_disprove : ¬ (∀ (A : Type) (op : A → A → A), L117 A op → L715 A op) := by
  intro claim
  exact (by unfold L715; decide : ¬ L715 Bool m5) (claim Bool m5 (by unfold L117; decide))
#print axioms c117_715_disprove

theorem c117_4441_disprove : ¬ (∀ (A : Type) (op : A → A → A), L117 A op → L4441 A op) := by
  intro claim
  exact (by unfold L4441; decide : ¬ L4441 Bool m5) (claim Bool m5 (by unfold L117; decide))
#print axioms c117_4441_disprove

theorem c45_4124_prove : (∀ (A : Type) (op : A → A → A), L45 A op → L4124 A op) := by
  intro A op h x y z
  exact (h x y (op (op x x) z))
#print axioms c45_4124_prove
