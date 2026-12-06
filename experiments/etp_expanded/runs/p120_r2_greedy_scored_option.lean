import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L129 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y y) z))
def L295 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) y)
def L2594 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z y) z)) z)
def L3398 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y (op x z)))
def L3459 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op x y) y))
def L3481 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op (op y x) x))
def L3616 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z x) x))
def L4033 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op z z)) w)
def L4278 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x x)) = (op y (op z x))
def L4572 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op w w) x)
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

theorem c3398_2594_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3398 A op → L2594 A op) := by
  intro claim
  exact (by unfold L2594; decide : ¬ L2594 Bool m0) (claim Bool m0 (by unfold L3398; decide))
#print axioms c3398_2594_disprove

theorem c3398_4033_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3398 A op → L4033 A op) := by
  intro claim
  exact (by unfold L4033; decide : ¬ L4033 Bool m6) (claim Bool m6 (by unfold L3398; decide))
#print axioms c3398_4033_disprove

theorem c3398_4572_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3398 A op → L4572 A op) := by
  intro claim
  exact (by unfold L4572; decide : ¬ L4572 Bool m6) (claim Bool m6 (by unfold L3398; decide))
#print axioms c3398_4572_disprove

theorem c3398_4278_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3398 A op → L4278 A op) := by
  intro claim
  exact (by unfold L4278; decide : ¬ L4278 Bool m6) (claim Bool m6 (by unfold L3398; decide))
#print axioms c3398_4278_disprove

theorem c3398_295_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3398 A op → L295 A op) := by
  intro claim
  exact (by unfold L295; decide : ¬ L295 Bool m0) (claim Bool m0 (by unfold L3398; decide))
#print axioms c3398_295_disprove

theorem c3398_3616_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3398 A op → L3616 A op) := by
  intro claim
  exact (by unfold L3616; decide : ¬ L3616 Bool m6) (claim Bool m6 (by unfold L3398; decide))
#print axioms c3398_3616_disprove

theorem c3398_129_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3398 A op → L129 A op) := by
  intro claim
  exact (by unfold L129; decide : ¬ L129 Bool m0) (claim Bool m0 (by unfold L3398; decide))
#print axioms c3398_129_disprove
