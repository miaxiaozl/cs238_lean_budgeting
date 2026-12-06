import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L350 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z x))
def L492 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op z y))))
def L956 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z x) (op w y)))
def L1578 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y (op z y)))
def L1697 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op (op y z) x))
def L1922 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y x)) (op x y))
def L2735 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) (op x x)) z)
def L3414 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z (op x y)))
def L3557 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op y x) z))
def L3643 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w z) x))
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

theorem c3557_1922_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3557 A op → L1922 A op) := by
  intro claim
  exact (by unfold L1922; decide : ¬ L1922 Bool m0) (claim Bool m0 (by unfold L3557; decide))
#print axioms c3557_1922_disprove

theorem c3557_1578_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3557 A op → L1578 A op) := by
  intro claim
  exact (by unfold L1578; decide : ¬ L1578 Bool m0) (claim Bool m0 (by unfold L3557; decide))
#print axioms c3557_1578_disprove

theorem c3557_956_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3557 A op → L956 A op) := by
  intro claim
  exact (by unfold L956; decide : ¬ L956 Bool m0) (claim Bool m0 (by unfold L3557; decide))
#print axioms c3557_956_disprove

theorem c3557_492_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3557 A op → L492 A op) := by
  intro claim
  exact (by unfold L492; decide : ¬ L492 Bool m0) (claim Bool m0 (by unfold L3557; decide))
#print axioms c3557_492_disprove

theorem c3557_2735_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3557 A op → L2735 A op) := by
  intro claim
  exact (by unfold L2735; decide : ¬ L2735 Bool m0) (claim Bool m0 (by unfold L3557; decide))
#print axioms c3557_2735_disprove

theorem c3557_1697_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3557 A op → L1697 A op) := by
  intro claim
  exact (by unfold L1697; decide : ¬ L1697 Bool m0) (claim Bool m0 (by unfold L3557; decide))
#print axioms c3557_1697_disprove

theorem c350_3643_prove : (∀ (A : Type) (op : A → A → A), L350 A op → L3643 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v2 v0) v3))
  exact (derived6 x y z (op (op w z) x))
#print axioms c350_3643_prove

theorem c44_3414_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3414 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op z (op x y)))
#print axioms c44_3414_prove

theorem c44_3643_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3643 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op (op w z) x))
#print axioms c44_3643_prove

theorem c41_3414_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3414 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op z (op x y)))
#print axioms c41_3414_prove

theorem c350_3414_prove : (∀ (A : Type) (op : A → A → A), L350 A op → L3414 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v2 v3)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (h v3 (op v3 v0) v2))
  exact (derived2 x y z (op x y))
#print axioms c350_3414_prove

theorem c41_3643_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3643 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op w z) x))
#print axioms c41_3643_prove
