import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L13 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x x))
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L356 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w z))
def L984 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z z) (op y w)))
def L1375 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z y) z) y))
def L1781 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y z) y))
def L2417 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w x))) z)
def L3453 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op w (op u w)))
def L3879 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op x x)) z)
def L4210 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z y) x) z)
def L4294 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op y (op y z))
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

theorem c4294_984_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4294 A op → L984 A op) := by
  intro claim
  exact (by unfold L984; decide : ¬ L984 Bool m0) (claim Bool m0 (by unfold L4294; decide))
#print axioms c4294_984_disprove

theorem c4294_13_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4294 A op → L13 A op) := by
  intro claim
  exact (by unfold L13; decide : ¬ L13 Bool m0) (claim Bool m0 (by unfold L4294; decide))
#print axioms c4294_13_disprove

theorem c4294_1375_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4294 A op → L1375 A op) := by
  intro claim
  exact (by unfold L1375; decide : ¬ L1375 Bool m0) (claim Bool m0 (by unfold L4294; decide))
#print axioms c4294_1375_disprove

theorem c41_3879_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3879 A op) := by
  intro A op h x y z
  exact (h x (op y (op x x)) z)
#print axioms c41_3879_prove

theorem c4294_1781_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4294 A op → L1781 A op) := by
  intro claim
  exact (by unfold L1781; decide : ¬ L1781 Bool m0) (claim Bool m0 (by unfold L4294; decide))
#print axioms c4294_1781_disprove

theorem c4294_2417_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4294 A op → L2417 A op) := by
  intro claim
  exact (by unfold L2417; decide : ¬ L2417 Bool m0) (claim Bool m0 (by unfold L4294; decide))
#print axioms c4294_2417_disprove

theorem c356_3879_prove : (∀ (A : Type) (op : A → A → A), L356 A op → L3879 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x x (op y (op x x)) z)
#print axioms c356_3879_prove

theorem c46_3453_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3453 A op) := by
  intro A op h u w x y z
  exact (h (op w (op u w)) x y z)
#print axioms c46_3453_prove

theorem c41_3453_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3453 A op) := by
  intro A op h u w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op w (op u w)))
#print axioms c41_3453_prove

theorem c356_4210_prove : (∀ (A : Type) (op : A → A → A), L356 A op → L4210 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y (op (op z y) x) z)
#print axioms c356_4210_prove

theorem c46_3879_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3879 A op) := by
  intro A op h x y z
  exact (h z x x (op y (op x x)))
#print axioms c46_3879_prove

theorem c41_4210_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4210 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op (op z y) x) z)
#print axioms c41_4210_prove

theorem c46_4210_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4210 A op) := by
  intro A op h x y z
  exact (h z x y (op (op z y) x))
#print axioms c46_4210_prove

theorem c356_3453_prove : (∀ (A : Type) (op : A → A → A), L356 A op → L3453 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z (op w (op u w)))
#print axioms c356_3453_prove
