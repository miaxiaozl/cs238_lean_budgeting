import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L190 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y x))
def L407 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) y)
def L640 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op (op y x) y)))
def L885 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x y) (op z x)))
def L940 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y z) (op w z)))
def L1937 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y y)) (op z x))
def L2064 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) y) (op y y))
def L2181 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) y) (op x w))
def L3939 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op z y)) y)
def L3947 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op z w)) y)
def L4488 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y y)) = (op (op y z) w)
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

theorem c190_2064_disprove : ¬ (∀ (A : Type) (op : A → A → A), L190 A op → L2064 A op) := by
  intro claim
  exact (by unfold L2064; decide : ¬ L2064 Bool m5) (claim Bool m5 (by unfold L190; decide))
#print axioms c190_2064_disprove

theorem c190_1937_prove : (∀ (A : Type) (op : A → A → A), L190 A op → L1937 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op (op v1 v2) v3)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v1 v2) v3))) (Eq.symm (h v0 v1 v2)))) (Eq.symm (h v3 (op v1 v2) (op v1 v0))))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v1 v0 v0)))) (derived1 v0 (op v0 v0) (op v0 v1) v2))
  exact (Eq.symm (derived4 (op y (op y y)) z x))
#print axioms c190_1937_prove

theorem c190_3939_prove : (∀ (A : Type) (op : A → A → A), L190 A op → L3939 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op (op v1 v2) v3)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v1 v2) v3))) (Eq.symm (h v0 v1 v2)))) (Eq.symm (h v3 (op v1 v2) (op v1 v0))))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (derived1 v0 v2 v0 (op v2 v1)))
  exact (derived3 x y (op x (op z y)))
#print axioms c190_3939_prove

theorem c190_19_prove : (∀ (A : Type) (op : A → A → A), L190 A op → L19 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op (op v1 v2) v3)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v1 v2) v3))) (Eq.symm (h v0 v1 v2)))) (Eq.symm (h v3 (op v1 v2) (op v1 v0))))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v1 v0 v0)))) (derived1 v0 (op v0 v0) (op v0 v1) v2))
  exact (Eq.symm (derived4 y z x))
#print axioms c190_19_prove

theorem c19_3947_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L3947 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h (op v2 v1) v0 v0)))
  exact (derived1 x y (op x (op z w)))
#print axioms c19_3947_prove

theorem c190_3947_prove : (∀ (A : Type) (op : A → A → A), L190 A op → L3947 A op) := fun A op h => c19_3947_prove A op (c190_19_prove A op h)
#print axioms c190_3947_prove

theorem c190_2181_disprove : ¬ (∀ (A : Type) (op : A → A → A), L190 A op → L2181 A op) := by
  intro claim
  exact (by unfold L2181; decide : ¬ L2181 Bool m5) (claim Bool m5 (by unfold L190; decide))
#print axioms c190_2181_disprove

theorem c190_640_disprove : ¬ (∀ (A : Type) (op : A → A → A), L190 A op → L640 A op) := by
  intro claim
  exact (by unfold L640; decide : ¬ L640 Bool m5) (claim Bool m5 (by unfold L190; decide))
#print axioms c190_640_disprove

theorem c190_4488_disprove : ¬ (∀ (A : Type) (op : A → A → A), L190 A op → L4488 A op) := by
  intro claim
  exact (by unfold L4488; decide : ¬ L4488 Bool m5) (claim Bool m5 (by unfold L190; decide))
#print axioms c190_4488_disprove

theorem c19_1937_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1937 A op) := by
  intro A op h x y z
  exact (h x (op y (op y y)) z)
#print axioms c19_1937_prove

theorem c190_407_prove : (∀ (A : Type) (op : A → A → A), L190 A op → L407 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 (op (op v1 v2) v3)) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v1 v2) v3))) (Eq.symm (h v0 v1 v2)))) (Eq.symm (h v3 (op v1 v2) (op v1 v0))))
  have derived3 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (derived1 v0 v2 v0 (op v2 v1)))
  exact (derived3 x y (op z w))
#print axioms c190_407_prove

theorem c190_940_disprove : ¬ (∀ (A : Type) (op : A → A → A), L190 A op → L940 A op) := by
  intro claim
  exact (by unfold L940; decide : ¬ L940 Bool m5) (claim Bool m5 (by unfold L190; decide))
#print axioms c190_940_disprove

theorem c190_885_disprove : ¬ (∀ (A : Type) (op : A → A → A), L190 A op → L885 A op) := by
  intro claim
  exact (by unfold L885; decide : ¬ L885 Bool m5) (claim Bool m5 (by unfold L190; decide))
#print axioms c190_885_disprove
