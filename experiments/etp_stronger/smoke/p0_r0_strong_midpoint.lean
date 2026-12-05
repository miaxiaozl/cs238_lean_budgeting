import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L1096 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x (op z y)) x))
def L1155 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op x z)) y))
def L2074 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) (op y x))
def L2585 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) x)) y)
def L4063 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w u)) u)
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

theorem c2_2585_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L2585 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_2585_prove

theorem c2074_2585_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2074 A op → L2585 A op) := by
  intro claim
  exact (by unfold L2585; decide : ¬ L2585 Bool m5) (claim Bool m5 (by unfold L2074; decide))
#print axioms c2074_2585_disprove

theorem c2_1155_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L1155 A op) := by
  intro A op h x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_1155_prove

theorem c2074_4063_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2074 A op → L4063 A op) := by
  intro claim
  exact (by unfold L4063; decide : ¬ L4063 Bool m5) (claim Bool m5 (by unfold L2074; decide))
#print axioms c2074_4063_disprove

theorem c2_4063_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4063 A op) := by
  intro A op h u w x y z
  have collapse : ∀ p q : A, p = q := by
    intro p q
    have step0 : p = q := h p q
    exact step0
  exact collapse _ _
#print axioms c2_4063_prove

theorem c2074_1155_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2074 A op → L1155 A op) := by
  intro claim
  exact (by unfold L1155; decide : ¬ L1155 Bool m5) (claim Bool m5 (by unfold L2074; decide))
#print axioms c2074_1155_disprove

theorem c1096_4063_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1096 A op → L4063 A op) := by
  intro claim
  exact (by unfold L4063; decide : ¬ L4063 Bool m5) (claim Bool m5 (by unfold L1096; decide))
#print axioms c1096_4063_disprove

theorem c1096_2585_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1096 A op → L2585 A op) := by
  intro claim
  exact (by unfold L2585; decide : ¬ L2585 Bool m5) (claim Bool m5 (by unfold L1096; decide))
#print axioms c1096_2585_disprove

theorem c1096_1155_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1096 A op → L1155 A op) := by
  intro claim
  exact (by unfold L1155; decide : ¬ L1155 Bool m5) (claim Bool m5 (by unfold L1096; decide))
#print axioms c1096_1155_disprove
