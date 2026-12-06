import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L25 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) x)
def L158 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op x z))
def L164 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z z))
def L516 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op y (op z x))))
def L612 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op u u))))
def L1449 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op x (op z z)))
def L2182 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) y) (op y x))
def L2431 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w w))) y)
def L2511 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x y) z)) z)
def L3762 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y y) (op y y))
def L3838 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op x z))
def L4309 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op z (op w x))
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

theorem c1449_2182_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1449 A op → L2182 A op) := by
  intro claim
  exact (by unfold L2182; decide : ¬ L2182 Bool m3) (claim Bool m3 (by unfold L1449; decide))
#print axioms c1449_2182_disprove

theorem c1449_3762_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1449 A op → L3762 A op) := by
  intro claim
  exact (by unfold L3762; decide : ¬ L3762 Bool m3) (claim Bool m3 (by unfold L1449; decide))
#print axioms c1449_3762_disprove

theorem c1449_2431_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1449 A op → L2431 A op) := by
  intro claim
  exact (by unfold L2431; decide : ¬ L2431 Bool m3) (claim Bool m3 (by unfold L1449; decide))
#print axioms c1449_2431_disprove

theorem c1449_158_prove : (∀ (A : Type) (op : A → A → A), L1449 A op → L158 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) (op v0 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) (op v0 hole))) (Eq.symm (h v2 (op v0 v0) v0)))) (Eq.symm (h v0 v1 (op v2 (op v0 v0)))))
  exact (Eq.symm (derived1 x y z))
#print axioms c1449_158_prove

theorem c1449_2511_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1449 A op → L2511 A op) := by
  intro claim
  exact (by unfold L2511; decide : ¬ L2511 Bool m3) (claim Bool m3 (by unfold L1449; decide))
#print axioms c1449_2511_disprove

theorem c1449_516_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1449 A op → L516 A op) := by
  intro claim
  exact (by unfold L516; decide : ¬ L516 Bool m3) (claim Bool m3 (by unfold L1449; decide))
#print axioms c1449_516_disprove

theorem c1449_612_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1449 A op → L612 A op) := by
  intro claim
  exact (by unfold L612; decide : ¬ L612 Bool m3) (claim Bool m3 (by unfold L1449; decide))
#print axioms c1449_612_disprove

theorem c1449_4309_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1449 A op → L4309 A op) := by
  intro claim
  exact (by unfold L4309; decide : ¬ L4309 Bool m3) (claim Bool m3 (by unfold L1449; decide))
#print axioms c1449_4309_disprove

theorem c1449_3838_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1449 A op → L3838 A op) := by
  intro claim
  exact (by unfold L3838; decide : ¬ L3838 Bool m3) (claim Bool m3 (by unfold L1449; decide))
#print axioms c1449_3838_disprove
