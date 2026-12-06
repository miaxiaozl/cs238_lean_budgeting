import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L514 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op y (op y y))))
def L1613 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w (op z x)))
def L2201 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) z) (op y z))
def L2465 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op (op y x) z)) w)
def L2745 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op y x)) z)
def L2774 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op x y)) x)
def L3255 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x (op y x)))
def L3256 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op x (op y y)))
def L3257 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op x (op y z)))
def L3323 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op y (op z z)))
def L3411 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y (op w w)))
def L3507 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x x) = (op y (op (op z w) u))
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

theorem c3257_3256_prove : (∀ (A : Type) (op : A → A → A), L3257 A op → L3256 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c3257_3256_prove

theorem c3257_3255_prove : (∀ (A : Type) (op : A → A → A), L3257 A op → L3255 A op) := by
  intro A op h x y
  exact (h x y x)
#print axioms c3257_3255_prove

theorem c3257_2774_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3257 A op → L2774 A op) := by
  intro claim
  exact (by unfold L2774; decide : ¬ L2774 Bool m0) (claim Bool m0 (by unfold L3257; decide))
#print axioms c3257_2774_disprove

theorem c3257_2201_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3257 A op → L2201 A op) := by
  intro claim
  exact (by unfold L2201; decide : ¬ L2201 Bool m0) (claim Bool m0 (by unfold L3257; decide))
#print axioms c3257_2201_disprove

theorem c3257_3507_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3257 A op → L3507 A op) := by
  intro claim
  exact (by unfold L3507; decide : ¬ L3507 Bool m3) (claim Bool m3 (by unfold L3257; decide))
#print axioms c3257_3507_disprove

theorem c3257_514_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3257 A op → L514 A op) := by
  intro claim
  exact (by unfold L514; decide : ¬ L514 Bool m0) (claim Bool m0 (by unfold L3257; decide))
#print axioms c3257_514_disprove

theorem c3257_1613_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3257 A op → L1613 A op) := by
  intro claim
  exact (by unfold L1613; decide : ¬ L1613 Bool m0) (claim Bool m0 (by unfold L3257; decide))
#print axioms c3257_1613_disprove

theorem c3257_3411_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3257 A op → L3411 A op) := by
  intro claim
  exact (by unfold L3411; decide : ¬ L3411 Bool m3) (claim Bool m3 (by unfold L3257; decide))
#print axioms c3257_3411_disprove

theorem c3257_2745_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3257 A op → L2745 A op) := by
  intro claim
  exact (by unfold L2745; decide : ¬ L2745 Bool m0) (claim Bool m0 (by unfold L3257; decide))
#print axioms c3257_2745_disprove

theorem c3257_2465_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3257 A op → L2465 A op) := by
  intro claim
  exact (by unfold L2465; decide : ¬ L2465 Bool m0) (claim Bool m0 (by unfold L3257; decide))
#print axioms c3257_2465_disprove
