import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L312 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op x x))
def L364 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op y x) x)
def L399 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z y) y)
def L852 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y z) (op x x)))
def L1477 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op x y) (op z (op w u)))
def L1537 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op z (op x z)))
def L1827 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w u) y))
def L2031 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op u z))
def L2419 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z (op w x))) u)
def L3140 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y y) x) x) y)
def L3276 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op x (op z z)))
def L4494 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op z y) y)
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

theorem c4494_1537_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4494 A op → L1537 A op) := by
  intro claim
  exact (by unfold L1537; decide : ¬ L1537 Bool m0) (claim Bool m0 (by unfold L4494; decide))
#print axioms c4494_1537_disprove

theorem c4494_852_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4494 A op → L852 A op) := by
  intro claim
  exact (by unfold L852; decide : ¬ L852 Bool m0) (claim Bool m0 (by unfold L4494; decide))
#print axioms c4494_852_disprove

theorem c4494_1477_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4494 A op → L1477 A op) := by
  intro claim
  exact (by unfold L1477; decide : ¬ L1477 Bool m0) (claim Bool m0 (by unfold L4494; decide))
#print axioms c4494_1477_disprove

theorem c4494_1827_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4494 A op → L1827 A op) := by
  intro claim
  exact (by unfold L1827; decide : ¬ L1827 Bool m0) (claim Bool m0 (by unfold L4494; decide))
#print axioms c4494_1827_disprove

theorem c4494_2419_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4494 A op → L2419 A op) := by
  intro claim
  exact (by unfold L2419; decide : ¬ L2419 Bool m0) (claim Bool m0 (by unfold L4494; decide))
#print axioms c4494_2419_disprove

theorem c4494_3140_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4494 A op → L3140 A op) := by
  intro claim
  exact (by unfold L3140; decide : ¬ L3140 Bool m0) (claim Bool m0 (by unfold L4494; decide))
#print axioms c4494_3140_disprove

theorem c4494_2031_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4494 A op → L2031 A op) := by
  intro claim
  exact (by unfold L2031; decide : ¬ L2031 Bool m0) (claim Bool m0 (by unfold L4494; decide))
#print axioms c4494_2031_disprove

theorem c4494_3276_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4494 A op → L3276 A op) := by
  intro claim
  exact (by unfold L3276; decide : ¬ L3276 Bool m10) (claim Bool m10 (by unfold L4494; decide))
#print axioms c4494_3276_disprove
