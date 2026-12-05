import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L922 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y y) (op z x)))
def L2256 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y (op x y))) x)
def L2444 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op (op x x) y)) y)
def L2898 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op x (op y z)) w) u)
def L4518 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op x w) x)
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

theorem c4518_922_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4518 A op → L922 A op) := by
  intro claim
  exact (by unfold L922; decide : ¬ L922 Bool m0) (claim Bool m0 (by unfold L4518; decide))
#print axioms c4518_922_disprove

theorem c4518_2256_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4518 A op → L2256 A op) := by
  intro claim
  exact (by unfold L2256; decide : ¬ L2256 Bool m0) (claim Bool m0 (by unfold L4518; decide))
#print axioms c4518_2256_disprove

theorem c2898_922_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2898 A op → L922 A op) := by
  intro claim
  exact (by unfold L922; decide : ¬ L922 Bool m12) (claim Bool m12 (by unfold L2898; decide))
#print axioms c2898_922_disprove

theorem c4518_2444_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4518 A op → L2444 A op) := by
  intro claim
  exact (by unfold L2444; decide : ¬ L2444 Bool m0) (claim Bool m0 (by unfold L4518; decide))
#print axioms c4518_2444_disprove

theorem c25_2256_prove : (∀ (A : Type) (op : A → A → A), L25 A op → L2256 A op) := by
  intro A op h x y
  exact (h x (op y (op x y)))
#print axioms c25_2256_prove

theorem c2_922_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L922 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_922_prove

theorem c2_2444_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2444 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2444_prove

theorem c2_2256_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2256 A op) := by
  intro A op h x y
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2256_prove
