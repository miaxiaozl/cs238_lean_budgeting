import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L23 (A : Type) (op : A → A → A) := ∀ x : A, x = (op (op x x) x)
def L218 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x x)) x)
def L632 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op (op x y) x)))
def L728 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op (op z y) y)))
def L998 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op z w) (op x u)))
def L1063 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op z z)) x))
def L1507 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op z y)))
def L1939 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y y)) (op z z))
def L3451 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op u y)))
def L3464 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op y y) x))
def L3499 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op z z) x))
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

theorem c632_1063_disprove : ¬ (∀ (A : Type) (op : A → A → A), L632 A op → L1063 A op) := by
  intro claim
  exact (by unfold L1063; decide : ¬ L1063 Bool m6) (claim Bool m6 (by unfold L632; decide))
#print axioms c632_1063_disprove

theorem c632_218_disprove : ¬ (∀ (A : Type) (op : A → A → A), L632 A op → L218 A op) := by
  intro claim
  exact (by unfold L218; decide : ¬ L218 Bool m6) (claim Bool m6 (by unfold L632; decide))
#print axioms c632_218_disprove

theorem c632_1507_disprove : ¬ (∀ (A : Type) (op : A → A → A), L632 A op → L1507 A op) := by
  intro claim
  exact (by unfold L1507; decide : ¬ L1507 Bool m10) (claim Bool m10 (by unfold L632; decide))
#print axioms c632_1507_disprove

theorem c632_3499_disprove : ¬ (∀ (A : Type) (op : A → A → A), L632 A op → L3499 A op) := by
  intro claim
  exact (by unfold L3499; decide : ¬ L3499 Bool m6) (claim Bool m6 (by unfold L632; decide))
#print axioms c632_3499_disprove

theorem c632_728_disprove : ¬ (∀ (A : Type) (op : A → A → A), L632 A op → L728 A op) := by
  intro claim
  exact (by unfold L728; decide : ¬ L728 Bool m6) (claim Bool m6 (by unfold L632; decide))
#print axioms c632_728_disprove

theorem c632_998_disprove : ¬ (∀ (A : Type) (op : A → A → A), L632 A op → L998 A op) := by
  intro claim
  exact (by unfold L998; decide : ¬ L998 Bool m6) (claim Bool m6 (by unfold L632; decide))
#print axioms c632_998_disprove

theorem c632_3451_disprove : ¬ (∀ (A : Type) (op : A → A → A), L632 A op → L3451 A op) := by
  intro claim
  exact (by unfold L3451; decide : ¬ L3451 Bool m6) (claim Bool m6 (by unfold L632; decide))
#print axioms c632_3451_disprove

theorem c632_1939_disprove : ¬ (∀ (A : Type) (op : A → A → A), L632 A op → L1939 A op) := by
  intro claim
  exact (by unfold L1939; decide : ¬ L1939 Bool m6) (claim Bool m6 (by unfold L632; decide))
#print axioms c632_1939_disprove
