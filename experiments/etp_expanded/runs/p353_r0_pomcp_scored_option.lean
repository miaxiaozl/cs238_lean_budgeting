import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L36 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) z)
def L426 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x (op x x))))
def L559 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op y y))))
def L579 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op z x))))
def L583 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op z (op w x))))
def L1884 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x x)) (op x x))
def L1886 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x x)) (op x z))
def L3123 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) x) y)
def L3300 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op z (op w x)))
def L4089 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op (op (op y x) z) w)
def L4188 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op y z) w) z)
def L4683 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) z) = (op (op y w) u)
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

theorem c583_579_prove : (∀ (A : Type) (op : A → A → A), L583 A op → L579 A op) := by
  intro A op h x y z
  exact (h z x y z)
#print axioms c583_579_prove

theorem c583_4188_disprove : ¬ (∀ (A : Type) (op : A → A → A), L583 A op → L4188 A op) := by
  intro claim
  exact (by unfold L4188; decide : ¬ L4188 Bool m5) (claim Bool m5 (by unfold L583; decide))
#print axioms c583_4188_disprove

theorem c583_36_disprove : ¬ (∀ (A : Type) (op : A → A → A), L583 A op → L36 A op) := by
  intro claim
  exact (by unfold L36; decide : ¬ L36 Bool m5) (claim Bool m5 (by unfold L583; decide))
#print axioms c583_36_disprove

theorem c583_426_prove : (∀ (A : Type) (op : A → A → A), L583 A op → L426 A op) := by
  intro A op h x y
  have derived3 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 (op v1 v2))) = (op v3 (op v3 (op v4 v2))) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op v1 (op v1 hole)))) (Eq.symm (h v4 v2 v0 v3)))) (Eq.symm (h v0 (op v3 (op v3 (op v4 v2))) v0 v1)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 (op v2 v3)))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (derived3 v1 v2 v3 v0 v0)))) (Eq.symm (h v0 v3 v0 v0)))
  exact (Eq.symm (derived5 x y x x))
#print axioms c583_426_prove

theorem c583_4683_disprove : ¬ (∀ (A : Type) (op : A → A → A), L583 A op → L4683 A op) := by
  intro claim
  exact (by unfold L4683; decide : ¬ L4683 Bool m5) (claim Bool m5 (by unfold L583; decide))
#print axioms c583_4683_disprove

theorem c583_1886_disprove : ¬ (∀ (A : Type) (op : A → A → A), L583 A op → L1886 A op) := by
  intro claim
  exact (by unfold L1886; decide : ¬ L1886 Bool m5) (claim Bool m5 (by unfold L583; decide))
#print axioms c583_1886_disprove

theorem c583_559_disprove : ¬ (∀ (A : Type) (op : A → A → A), L583 A op → L559 A op) := by
  intro claim
  exact (by unfold L559; decide : ¬ L559 Bool m5) (claim Bool m5 (by unfold L583; decide))
#print axioms c583_559_disprove

theorem c583_4089_disprove : ¬ (∀ (A : Type) (op : A → A → A), L583 A op → L4089 A op) := by
  intro claim
  exact (by unfold L4089; decide : ¬ L4089 Bool m5) (claim Bool m5 (by unfold L583; decide))
#print axioms c583_4089_disprove

theorem c583_3123_disprove : ¬ (∀ (A : Type) (op : A → A → A), L583 A op → L3123 A op) := by
  intro claim
  exact (by unfold L3123; decide : ¬ L3123 Bool m5) (claim Bool m5 (by unfold L583; decide))
#print axioms c583_3123_disprove
