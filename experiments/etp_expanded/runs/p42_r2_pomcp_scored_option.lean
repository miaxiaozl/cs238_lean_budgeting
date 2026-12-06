import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L31 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y y) x)
def L82 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op x x)))
def L904 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op x z) (op w w)))
def L1586 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op z (op x x)))
def L1665 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op z x) y))
def L2359 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op z w))) x)
def L2769 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y y) (op z w)) u)
def L3192 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) x) w) u)
def L3299 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op z (op z w)))
def L3419 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op y z)))
def L4369 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op z (op y x))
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

theorem c2359_31_prove : (∀ (A : Type) (op : A → A → A), L2359 A op → L31 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 v4 v5 : A, (op (op (op v0 (op v0 (op v1 v2))) (op v3 v4)) v5) = v5 := fun v0 v1 v2 v3 v4 v5 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v5)) (Eq.symm (h v2 (op (op v0 (op v0 (op v1 v2))) (op v3 v4)) v0 v1)))) (Eq.symm (h v4 v5 (op v0 (op v0 (op v1 v2))) v3)))
  have derived3 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v0 (op v0 v1) v0 v0)))) (derived2 v0 v0 v0 v0 v1 v2))
  exact (Eq.symm (derived3 y y x))
#print axioms c2359_31_prove

theorem c2359_1665_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2359 A op → L1665 A op) := by
  intro claim
  exact (by unfold L1665; decide : ¬ L1665 Bool m10) (claim Bool m10 (by unfold L2359; decide))
#print axioms c2359_1665_disprove

theorem c2359_3419_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2359 A op → L3419 A op) := by
  intro claim
  exact (by unfold L3419; decide : ¬ L3419 Bool m10) (claim Bool m10 (by unfold L2359; decide))
#print axioms c2359_3419_disprove

theorem c2359_3192_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2359 A op → L3192 A op) := by
  intro claim
  exact (by unfold L3192; decide : ¬ L3192 Bool m10) (claim Bool m10 (by unfold L2359; decide))
#print axioms c2359_3192_disprove

theorem c2359_904_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2359 A op → L904 A op) := by
  intro claim
  exact (by unfold L904; decide : ¬ L904 Bool m10) (claim Bool m10 (by unfold L2359; decide))
#print axioms c2359_904_disprove

theorem c2359_2769_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2359 A op → L2769 A op) := by
  intro claim
  exact (by unfold L2769; decide : ¬ L2769 Bool m10) (claim Bool m10 (by unfold L2359; decide))
#print axioms c2359_2769_disprove

theorem c2359_3299_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2359 A op → L3299 A op) := by
  intro claim
  exact (by unfold L3299; decide : ¬ L3299 Bool m10) (claim Bool m10 (by unfold L2359; decide))
#print axioms c2359_3299_disprove

theorem c2359_4369_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2359 A op → L4369 A op) := by
  intro claim
  exact (by unfold L4369; decide : ¬ L4369 Bool m10) (claim Bool m10 (by unfold L2359; decide))
#print axioms c2359_4369_disprove

theorem c5_1586_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1586 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op z (op x x)) (op y z)))) (Eq.symm (h (op x x) z))) (Eq.symm (h x x)))))
#print axioms c5_1586_prove

theorem c82_1586_prove : (∀ (A : Type) (op : A → A → A), L82 A op → L1586 A op) := by
  intro A op h x y z
  exact (h x (op y z) z)
#print axioms c82_1586_prove
