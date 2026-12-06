import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L439 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op y (op y x))))
def L569 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op y (op w w))))
def L2216 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op x u))
def L2689 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z z)) z)
def L2795 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op y z)) x)
def L2941 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y x)) y) z)
def L3133 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y x) z) z) w)
def L3253 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op x (op x (op x x)))
def L3315 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op y (op x x)))
def L4483 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op (op y y) y)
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

theorem c2795_3315_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2795 A op → L3315 A op) := by
  intro claim
  exact (by unfold L3315; decide : ¬ L3315 Bool m2) (claim Bool m2 (by unfold L2795; decide))
#print axioms c2795_3315_disprove

theorem c2795_3133_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2795 A op → L3133 A op) := by
  intro claim
  exact (by unfold L3133; decide : ¬ L3133 Bool m2) (claim Bool m2 (by unfold L2795; decide))
#print axioms c2795_3133_disprove

theorem c2795_569_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2795 A op → L569 A op) := by
  intro claim
  exact (by unfold L569; decide : ¬ L569 Bool m2) (claim Bool m2 (by unfold L2795; decide))
#print axioms c2795_569_disprove

theorem c2795_2216_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2795 A op → L2216 A op) := by
  intro claim
  exact (by unfold L2216; decide : ¬ L2216 Bool m2) (claim Bool m2 (by unfold L2795; decide))
#print axioms c2795_2216_disprove

theorem c2795_4483_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2795 A op → L4483 A op) := by
  intro claim
  exact (by unfold L4483; decide : ¬ L4483 Bool m2) (claim Bool m2 (by unfold L2795; decide))
#print axioms c2795_4483_disprove

theorem c2795_439_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2795 A op → L439 A op) := by
  intro claim
  exact (by unfold L439; decide : ¬ L439 Bool m2) (claim Bool m2 (by unfold L2795; decide))
#print axioms c2795_439_disprove

theorem c2795_2689_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2795 A op → L2689 A op) := by
  intro claim
  exact (by unfold L2689; decide : ¬ L2689 Bool m2) (claim Bool m2 (by unfold L2795; decide))
#print axioms c2795_2689_disprove

theorem c2795_2941_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2795 A op → L2941 A op) := by
  intro claim
  exact (by unfold L2941; decide : ¬ L2941 Bool m2) (claim Bool m2 (by unfold L2795; decide))
#print axioms c2795_2941_disprove
