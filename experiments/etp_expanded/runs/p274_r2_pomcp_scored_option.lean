import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L43 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y x)
def L265 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) y) z)
def L287 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) y)
def L387 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y y) x)
def L987 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) (op z z)))
def L1222 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op y (op (op z (op w u)) v))
def L1243 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op y x) y) z))
def L1494 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op y (op z x)))
def L1687 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op x z) x))
def L2404 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z (op z y))) z)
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

theorem c387_1243_disprove : ¬ (∀ (A : Type) (op : A → A → A), L387 A op → L1243 A op) := by
  intro claim
  exact (by unfold L1243; decide : ¬ L1243 Bool m0) (claim Bool m0 (by unfold L387; decide))
#print axioms c387_1243_disprove

theorem c387_2404_disprove : ¬ (∀ (A : Type) (op : A → A → A), L387 A op → L2404 A op) := by
  intro claim
  exact (by unfold L2404; decide : ¬ L2404 Bool m0) (claim Bool m0 (by unfold L387; decide))
#print axioms c387_2404_disprove

theorem c387_987_disprove : ¬ (∀ (A : Type) (op : A → A → A), L387 A op → L987 A op) := by
  intro claim
  exact (by unfold L987; decide : ¬ L987 Bool m0) (claim Bool m0 (by unfold L387; decide))
#print axioms c387_987_disprove

theorem c387_1687_disprove : ¬ (∀ (A : Type) (op : A → A → A), L387 A op → L1687 A op) := by
  intro claim
  exact (by unfold L1687; decide : ¬ L1687 Bool m0) (claim Bool m0 (by unfold L387; decide))
#print axioms c387_1687_disprove

theorem c387_287_disprove : ¬ (∀ (A : Type) (op : A → A → A), L387 A op → L287 A op) := by
  intro claim
  exact (by unfold L287; decide : ¬ L287 Bool m0) (claim Bool m0 (by unfold L387; decide))
#print axioms c387_287_disprove

theorem c387_1222_disprove : ¬ (∀ (A : Type) (op : A → A → A), L387 A op → L1222 A op) := by
  intro claim
  exact (by unfold L1222; decide : ¬ L1222 Bool m0) (claim Bool m0 (by unfold L387; decide))
#print axioms c387_1222_disprove

theorem c387_1494_disprove : ¬ (∀ (A : Type) (op : A → A → A), L387 A op → L1494 A op) := by
  intro claim
  exact (by unfold L1494; decide : ¬ L1494 Bool m0) (claim Bool m0 (by unfold L387; decide))
#print axioms c387_1494_disprove

theorem c387_265_disprove : ¬ (∀ (A : Type) (op : A → A → A), L387 A op → L265 A op) := by
  intro claim
  exact (by unfold L265; decide : ¬ L265 Bool m0) (claim Bool m0 (by unfold L387; decide))
#print axioms c387_265_disprove
