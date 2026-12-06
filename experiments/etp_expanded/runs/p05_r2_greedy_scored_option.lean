import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L520 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op x x))))
def L667 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op (op x x) y)))
def L668 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op x x) z)))
def L669 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op (op x y) x)))
def L847 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y y) (op y z)))
def L1418 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) w) w))
def L2737 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op x y)) y)
def L2741 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op x z)) z)
def L2813 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op z z)) y)
def L2940 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y (op y x)) y) y)
def L2979 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) y) z)
def L4478 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op x z) w)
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

theorem c2979_2813_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2979 A op → L2813 A op) := by
  intro claim
  exact (by unfold L2813; decide : ¬ L2813 Bool m6) (claim Bool m6 (by unfold L2979; decide))
#print axioms c2979_2813_disprove

theorem c2979_4478_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2979 A op → L4478 A op) := by
  intro claim
  exact (by unfold L4478; decide : ¬ L4478 Bool m6) (claim Bool m6 (by unfold L2979; decide))
#print axioms c2979_4478_disprove

theorem c2979_1418_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2979 A op → L1418 A op) := by
  intro claim
  exact (by unfold L1418; decide : ¬ L1418 Bool m6) (claim Bool m6 (by unfold L2979; decide))
#print axioms c2979_1418_disprove

theorem c2979_847_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2979 A op → L847 A op) := by
  intro claim
  exact (by unfold L847; decide : ¬ L847 Bool m6) (claim Bool m6 (by unfold L2979; decide))
#print axioms c2979_847_disprove

theorem c2979_520_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2979 A op → L520 A op) := by
  intro claim
  exact (by unfold L520; decide : ¬ L520 Bool m6) (claim Bool m6 (by unfold L2979; decide))
#print axioms c2979_520_disprove

theorem c2979_668_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2979 A op → L668 A op) := by
  intro claim
  exact (by unfold L668; decide : ¬ L668 Bool m6) (claim Bool m6 (by unfold L2979; decide))
#print axioms c2979_668_disprove

theorem c2979_669_prove : (∀ (A : Type) (op : A → A → A), L2979 A op → L669 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op v0 (op (op v1 (op (op v2 v3) v0)) v1)) v2) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op (op v1 (op (op v2 v3) v0)) v1)) v2)) (Eq.symm (h v0 v1 (op v2 v3))))) (Eq.symm (h v3 (op (op v1 (op (op v2 v3) v0)) v1) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op (op v2 v0) v2))) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 (op (op v2 v0) v2)))) (derived1 v2 v1 v2 v0))) (Eq.symm (h v1 v2 (op v1 (op (op v2 v0) v2)))))
  exact (Eq.symm (derived3 y x x))
#print axioms c2979_669_prove

theorem c2979_2940_prove : (∀ (A : Type) (op : A → A → A), L2979 A op → L2940 A op) := by
  intro A op h x y
  exact (h x y y)
#print axioms c2979_2940_prove
