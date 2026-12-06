import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L309 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op y x))
def L859 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y z) (op y w)))
def L2856 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x (op x y)) y) y)
def L2965 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y z)) z) y)
def L2977 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) y) x)
def L3464 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op y y) x))
def L3467 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op (op y z) x))
def L3758 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y y) (op x x))
def L3777 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op z y))
def L4065 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op (op (op x x) x) x)
def L4093 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op (op y y) y) x)
def L4310 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op z (op w y))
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

theorem c3467_3464_prove : (∀ (A : Type) (op : A → A → A), L3467 A op → L3464 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c3467_3464_prove

theorem c3467_4310_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3467 A op → L4310 A op) := by
  intro claim
  exact (by unfold L4310; decide : ¬ L4310 Bool m2) (claim Bool m2 (by unfold L3467; decide))
#print axioms c3467_4310_disprove

theorem c3467_3777_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3467 A op → L3777 A op) := by
  intro claim
  exact (by unfold L3777; decide : ¬ L3777 Bool m2) (claim Bool m2 (by unfold L3467; decide))
#print axioms c3467_3777_disprove

theorem c3467_4093_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3467 A op → L4093 A op) := by
  intro claim
  exact (by unfold L4093; decide : ¬ L4093 Bool m2) (claim Bool m2 (by unfold L3467; decide))
#print axioms c3467_4093_disprove

theorem c3467_2965_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3467 A op → L2965 A op) := by
  intro claim
  exact (by unfold L2965; decide : ¬ L2965 Bool m0) (claim Bool m0 (by unfold L3467; decide))
#print axioms c3467_2965_disprove

theorem c3467_859_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3467 A op → L859 A op) := by
  intro claim
  exact (by unfold L859; decide : ¬ L859 Bool m0) (claim Bool m0 (by unfold L3467; decide))
#print axioms c3467_859_disprove

theorem c3467_2977_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3467 A op → L2977 A op) := by
  intro claim
  exact (by unfold L2977; decide : ¬ L2977 Bool m0) (claim Bool m0 (by unfold L3467; decide))
#print axioms c3467_2977_disprove

theorem c3467_2856_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3467 A op → L2856 A op) := by
  intro claim
  exact (by unfold L2856; decide : ¬ L2856 Bool m0) (claim Bool m0 (by unfold L3467; decide))
#print axioms c3467_2856_disprove

theorem c3467_3758_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3467 A op → L3758 A op) := by
  intro claim
  exact (by unfold L3758; decide : ¬ L3758 Bool m2) (claim Bool m2 (by unfold L3467; decide))
#print axioms c3467_3758_disprove
