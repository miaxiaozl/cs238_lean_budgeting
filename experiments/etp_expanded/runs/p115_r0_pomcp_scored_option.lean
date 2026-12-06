import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L603 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op w x))))
def L2807 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op z x)) w)
def L3127 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) y) y)
def L3312 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x (op z y)))
def L3359 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y (op z y)))
def L3422 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op z y)))
def L3426 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z (op w y)))
def L3512 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op (op x y) y))
def L3597 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op x w) w))
def L3914 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op x x)) x)
def L4173 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op y y) z) w)
def L4312 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op z (op w w))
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

theorem c3426_3359_prove : (∀ (A : Type) (op : A → A → A), L3426 A op → L3359 A op) := by
  intro A op h x y z
  exact (h z x y y)
#print axioms c3426_3359_prove

theorem c3426_3422_prove : (∀ (A : Type) (op : A → A → A), L3426 A op → L3422 A op) := by
  intro A op h x y z
  exact (h z x y z)
#print axioms c3426_3422_prove

theorem c3426_3127_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3426 A op → L3127 A op) := by
  intro claim
  exact (by unfold L3127; decide : ¬ L3127 Bool m0) (claim Bool m0 (by unfold L3426; decide))
#print axioms c3426_3127_disprove

theorem c3426_4173_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3426 A op → L4173 A op) := by
  intro claim
  exact (by unfold L4173; decide : ¬ L4173 Bool m5) (claim Bool m5 (by unfold L3426; decide))
#print axioms c3426_4173_disprove

theorem c3426_3312_prove : (∀ (A : Type) (op : A → A → A), L3426 A op → L3312 A op) := by
  intro A op h x y z
  exact (h z x y x)
#print axioms c3426_3312_prove

theorem c3426_603_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3426 A op → L603 A op) := by
  intro claim
  exact (by unfold L603; decide : ¬ L603 Bool m0) (claim Bool m0 (by unfold L3426; decide))
#print axioms c3426_603_disprove

theorem c3426_4312_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3426 A op → L4312 A op) := by
  intro claim
  exact (by unfold L4312; decide : ¬ L4312 Bool m5) (claim Bool m5 (by unfold L3426; decide))
#print axioms c3426_4312_disprove

theorem c3426_3597_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3426 A op → L3597 A op) := by
  intro claim
  exact (by unfold L3597; decide : ¬ L3597 Bool m5) (claim Bool m5 (by unfold L3426; decide))
#print axioms c3426_3597_disprove

theorem c3426_3914_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3426 A op → L3914 A op) := by
  intro claim
  exact (by unfold L3914; decide : ¬ L3914 Bool m5) (claim Bool m5 (by unfold L3426; decide))
#print axioms c3426_3914_disprove

theorem c3426_2807_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3426 A op → L2807 A op) := by
  intro claim
  exact (by unfold L2807; decide : ¬ L2807 Bool m0) (claim Bool m0 (by unfold L3426; decide))
#print axioms c3426_2807_disprove

theorem c3426_3512_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3426 A op → L3512 A op) := by
  intro claim
  exact (by unfold L3512; decide : ¬ L3512 Bool m5) (claim Bool m5 (by unfold L3426; decide))
#print axioms c3426_3512_disprove
