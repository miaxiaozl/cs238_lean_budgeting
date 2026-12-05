import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L26 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) y)
def L122 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x z) z))
def L973 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z y) (op w y)))
def L1040 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op x y)) z))
def L1213 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op w w)) y))
def L1236 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op (op x y) z) z))
def L2444 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x x) y)) y)
def L2470 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op y y) y)) y)
def L2474 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y y) z)) z)
def L2543 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op y y) y)) x)
def L2565 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op y z) w)) w)
def L3511 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op (op x y) x))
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

theorem c2474_122_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2474 A op → L122 A op) := by
  intro claim
  exact (by unfold L122; decide : ¬ L122 Bool m3) (claim Bool m3 (by unfold L2474; decide))
#print axioms c2474_122_disprove

theorem c2474_973_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2474 A op → L973 A op) := by
  intro claim
  exact (by unfold L973; decide : ¬ L973 Bool m3) (claim Bool m3 (by unfold L2474; decide))
#print axioms c2474_973_disprove

theorem c2474_1236_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2474 A op → L1236 A op) := by
  intro claim
  exact (by unfold L1236; decide : ¬ L1236 Bool m3) (claim Bool m3 (by unfold L2474; decide))
#print axioms c2474_1236_disprove

theorem c2474_2565_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2474 A op → L2565 A op) := by
  intro claim
  exact (by unfold L2565; decide : ¬ L2565 Bool m3) (claim Bool m3 (by unfold L2474; decide))
#print axioms c2474_2565_disprove

theorem c2474_1213_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2474 A op → L1213 A op) := by
  intro claim
  exact (by unfold L1213; decide : ¬ L1213 Bool m3) (claim Bool m3 (by unfold L2474; decide))
#print axioms c2474_1213_disprove

theorem c2474_2543_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2474 A op → L2543 A op) := by
  intro claim
  exact (by unfold L2543; decide : ¬ L2543 Bool m3) (claim Bool m3 (by unfold L2474; decide))
#print axioms c2474_2543_disprove

theorem c2474_1040_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2474 A op → L1040 A op) := by
  intro claim
  exact (by unfold L1040; decide : ¬ L1040 Bool m3) (claim Bool m3 (by unfold L2474; decide))
#print axioms c2474_1040_disprove

theorem c2474_2470_prove : (∀ (A : Type) (op : A → A → A), L2474 A op → L2470 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c2474_2470_prove

theorem c2474_2444_prove : (∀ (A : Type) (op : A → A → A), L2474 A op → L2444 A op) := by
  intro A op h x y
  exact (h x x y)
#print axioms c2474_2444_prove
