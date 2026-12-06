import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L11 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y y))
def L211 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) x)
def L2673 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op y y)) y)
def L2677 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op y z)) z)
def L2830 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w y)) u)
def L3014 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z z)) y) w)
def L3298 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z (op z z)))
def L4012 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op y y)) w)
def L4260 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) w) w)
def L4438 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op x z) x)
def L4447 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op y y) z)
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

theorem c2677_2673_prove : (∀ (A : Type) (op : A → A → A), L2677 A op → L2673 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c2677_2673_prove

theorem c2677_211_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2677 A op → L211 A op) := by
  intro claim
  exact (by unfold L211; decide : ¬ L211 Bool m6) (claim Bool m6 (by unfold L2677; decide))
#print axioms c2677_211_disprove

theorem c2677_2830_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2677 A op → L2830 A op) := by
  intro claim
  exact (by unfold L2830; decide : ¬ L2830 Bool m6) (claim Bool m6 (by unfold L2677; decide))
#print axioms c2677_2830_disprove

theorem c2677_3014_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2677 A op → L3014 A op) := by
  intro claim
  exact (by unfold L3014; decide : ¬ L3014 Bool m6) (claim Bool m6 (by unfold L2677; decide))
#print axioms c2677_3014_disprove

theorem c2677_4438_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2677 A op → L4438 A op) := by
  intro claim
  exact (by unfold L4438; decide : ¬ L4438 Bool m6) (claim Bool m6 (by unfold L2677; decide))
#print axioms c2677_4438_disprove

theorem c2677_4012_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2677 A op → L4012 A op) := by
  intro claim
  exact (by unfold L4012; decide : ¬ L4012 Bool m6) (claim Bool m6 (by unfold L2677; decide))
#print axioms c2677_4012_disprove

theorem c2677_4447_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2677 A op → L4447 A op) := by
  intro claim
  exact (by unfold L4447; decide : ¬ L4447 Bool m6) (claim Bool m6 (by unfold L2677; decide))
#print axioms c2677_4447_disprove

theorem c2677_3298_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2677 A op → L3298 A op) := by
  intro claim
  exact (by unfold L3298; decide : ¬ L3298 Bool m6) (claim Bool m6 (by unfold L2677; decide))
#print axioms c2677_3298_disprove

theorem c2677_4260_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2677 A op → L4260 A op) := by
  intro claim
  exact (by unfold L4260; decide : ¬ L4260 Bool m6) (claim Bool m6 (by unfold L2677; decide))
#print axioms c2677_4260_disprove
