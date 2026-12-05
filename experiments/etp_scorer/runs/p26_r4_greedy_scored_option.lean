import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L348 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y z))
def L352 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z z))
def L3584 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x x) z))
def L3605 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y y) z))
def L3609 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op y z) z))
def L3622 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op z y) z))
def L3778 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) (op z z))
def L4011 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y y)) z)
def L4034 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op z w)) x)
def L4523 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op y x) x)
def L4595 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) x) = (op (op y z) z)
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

theorem c3605_352_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L352 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v0)) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 (op v3 v3) v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived7 z z x y))
#print axioms c3605_352_prove

theorem c352_3584_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3584 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y z (op (op x x) z))
#print axioms c352_3584_prove

theorem c3605_3584_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3584 A op) := fun A op h => c352_3584_prove A op (c3605_352_prove A op h)
#print axioms c3605_3584_prove

theorem c352_3609_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3609 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y z (op (op y z) z))
#print axioms c352_3609_prove

theorem c3605_3609_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3609 A op) := fun A op h => c352_3609_prove A op (c3605_352_prove A op h)
#print axioms c3605_3609_prove

theorem c352_3622_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3622 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y z (op (op z y) z))
#print axioms c352_3622_prove

theorem c3605_3622_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3622 A op) := fun A op h => c352_3622_prove A op (c3605_352_prove A op h)
#print axioms c3605_3622_prove

theorem c352_4011_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L4011 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y (op z (op y y)) z)
#print axioms c352_4011_prove

theorem c3605_4011_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4011 A op) := fun A op h => c352_4011_prove A op (c3605_352_prove A op h)
#print axioms c3605_4011_prove

theorem c352_4595_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L4595 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 (op x x) x (op y z) z)
#print axioms c352_4595_prove

theorem c3605_4595_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4595 A op) := fun A op h => c352_4595_prove A op (c3605_352_prove A op h)
#print axioms c3605_4595_prove

theorem c352_3778_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L3778 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y (op y z) (op z z))
#print axioms c352_3778_prove

theorem c3605_3778_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L3778 A op) := fun A op h => c352_3778_prove A op (c3605_352_prove A op h)
#print axioms c3605_3778_prove

theorem c352_4523_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L4523 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x (op y z) (op y x) x)
#print axioms c352_4523_prove

theorem c3605_4523_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4523 A op) := fun A op h => c352_4523_prove A op (c3605_352_prove A op h)
#print axioms c3605_4523_prove

theorem c352_4034_prove : (∀ (A : Type) (op : A → A → A), L352 A op → L4034 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v3 v0)))
  exact (derived1 x y (op z (op z w)) x)
#print axioms c352_4034_prove

theorem c3605_4034_prove : (∀ (A : Type) (op : A → A → A), L3605 A op → L4034 A op) := fun A op h => c352_4034_prove A op (c3605_352_prove A op h)
#print axioms c3605_4034_prove
