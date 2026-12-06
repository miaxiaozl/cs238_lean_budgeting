import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L8 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x (op x x))
def L101 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x y) x))
def L104 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) x))
def L789 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op z w) w)))
def L810 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w w) u)))
def L1025 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x (op y x)) x))
def L1111 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op x x)) z))
def L2495 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x x) x)) z)
def L3430 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w (op x x)))
def L4358 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op x (op z y))
def L4461 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z z) y)
def L4661 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op y z) z)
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

theorem c1025_8_prove : (∀ (A : Type) (op : A → A → A), L1025 A op → L8 A op) := by
  intro A op h x
  have derived1 : ∀ v0 : A, (op v0 (op v0 v0)) = v0 := fun v0 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v0))) (Eq.symm (h v0 v0)))) (Eq.symm (h v0 (op v0 (op v0 v0)))))
  exact (Eq.symm (derived1 x))
#print axioms c1025_8_prove

theorem c1025_4661_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1025 A op → L4661 A op) := by
  intro claim
  exact (by unfold L4661; decide : ¬ L4661 Bool m4) (claim Bool m4 (by unfold L1025; decide))
#print axioms c1025_4661_disprove

theorem c1025_4358_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1025 A op → L4358 A op) := by
  intro claim
  exact (by unfold L4358; decide : ¬ L4358 Bool m4) (claim Bool m4 (by unfold L1025; decide))
#print axioms c1025_4358_disprove

theorem c1025_1111_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1025 A op → L1111 A op) := by
  intro claim
  exact (by unfold L1111; decide : ¬ L1111 Bool m4) (claim Bool m4 (by unfold L1025; decide))
#print axioms c1025_1111_disprove

theorem c1025_2495_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1025 A op → L2495 A op) := by
  intro claim
  exact (by unfold L2495; decide : ¬ L2495 Bool m4) (claim Bool m4 (by unfold L1025; decide))
#print axioms c1025_2495_disprove

theorem c1025_4461_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1025 A op → L4461 A op) := by
  intro claim
  exact (by unfold L4461; decide : ¬ L4461 Bool m4) (claim Bool m4 (by unfold L1025; decide))
#print axioms c1025_4461_disprove

theorem c1025_3430_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1025 A op → L3430 A op) := by
  intro claim
  exact (by unfold L3430; decide : ¬ L3430 Bool m4) (claim Bool m4 (by unfold L1025; decide))
#print axioms c1025_3430_disprove

theorem c1025_810_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1025 A op → L810 A op) := by
  intro claim
  exact (by unfold L810; decide : ¬ L810 Bool m4) (claim Bool m4 (by unfold L1025; decide))
#print axioms c1025_810_disprove

theorem c1025_789_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1025 A op → L789 A op) := by
  intro claim
  exact (by unfold L789; decide : ¬ L789 Bool m4) (claim Bool m4 (by unfold L1025; decide))
#print axioms c1025_789_disprove
