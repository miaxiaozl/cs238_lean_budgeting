import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L488 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op y y))))
def L2496 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x x) y)) x)
def L2943 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y x)) z) y)
def L3022 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z z)) w) w)
def L3094 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) z) z) y)
def L3455 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, (op x y) = (op z (op w (op u v)))
def L3965 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y (op y y)) y)
def L4139 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) x) z)
def L4381 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op (op x x) y)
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

theorem c3094_2496_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3094 A op → L2496 A op) := by
  intro claim
  exact (by unfold L2496; decide : ¬ L2496 Bool m3) (claim Bool m3 (by unfold L3094; decide))
#print axioms c3094_2496_disprove

theorem c3094_3455_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3094 A op → L3455 A op) := by
  intro claim
  exact (by unfold L3455; decide : ¬ L3455 Bool m3) (claim Bool m3 (by unfold L3094; decide))
#print axioms c3094_3455_disprove

theorem c3094_488_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3094 A op → L488 A op) := by
  intro claim
  exact (by unfold L488; decide : ¬ L488 Bool m3) (claim Bool m3 (by unfold L3094; decide))
#print axioms c3094_488_disprove

theorem c3094_3965_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3094 A op → L3965 A op) := by
  intro claim
  exact (by unfold L3965; decide : ¬ L3965 Bool m3) (claim Bool m3 (by unfold L3094; decide))
#print axioms c3094_3965_disprove

theorem c3094_4139_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3094 A op → L4139 A op) := by
  intro claim
  exact (by unfold L4139; decide : ¬ L4139 Bool m6) (claim Bool m6 (by unfold L3094; decide))
#print axioms c3094_4139_disprove

theorem c3094_3022_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3094 A op → L3022 A op) := by
  intro claim
  exact (by unfold L3022; decide : ¬ L3022 Bool m3) (claim Bool m3 (by unfold L3094; decide))
#print axioms c3094_3022_disprove

theorem c3094_4381_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3094 A op → L4381 A op) := by
  intro claim
  exact (by unfold L4381; decide : ¬ L4381 Bool m3) (claim Bool m3 (by unfold L3094; decide))
#print axioms c3094_4381_disprove

theorem c3094_2943_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3094 A op → L2943 A op) := by
  intro claim
  exact (by unfold L2943; decide : ¬ L2943 Bool m3) (claim Bool m3 (by unfold L3094; decide))
#print axioms c3094_2943_disprove
