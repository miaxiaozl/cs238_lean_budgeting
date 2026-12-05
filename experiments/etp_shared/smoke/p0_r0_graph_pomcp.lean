import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L61 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z w)))
def L152 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op x y))
def L648 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op y z) w)))
def L665 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op x (op y (op (op z w) u)))
def L866 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y z) (op w z)))
def L868 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op x (op (op y z) (op w u)))
def L1070 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y (op z w)) w))
def L1238 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op y x) x) x))
def L3330 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z (op y y)))
def L3521 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op (op y y) x))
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

theorem c868_3521_prove : (∀ (A : Type) (op : A → A → A), L868 A op → L3521 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 (op v1 v2) v0 v0)))) (Eq.symm (h (op v0 v0) (op v0 v0) v0 v1 v2)))
  have derived4 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 v1 v0 v0)))) (derived1 v0 v1 (op (op v0 v0) (op v0 v0))))
  exact (Eq.trans (Eq.trans rfl (derived4 x y)) (Eq.symm (Eq.trans rfl (derived1 x (op y y) x))))
#print axioms c868_3521_prove

theorem c868_3330_prove : (∀ (A : Type) (op : A → A → A), L868 A op → L3330 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 (op v1 v2) v0 v0)))) (Eq.symm (h (op v0 v0) (op v0 v0) v0 v1 v2)))
  have derived4 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 v1 v0 v0)))) (derived1 v0 v1 (op (op v0 v0) (op v0 v0))))
  exact (Eq.trans (Eq.trans rfl (derived4 x y)) (Eq.symm (Eq.trans rfl (derived1 x z (op y y)))))
#print axioms c868_3330_prove

theorem c868_866_prove : (∀ (A : Type) (op : A → A → A), L868 A op → L866 A op) := by
  intro A op h w x y z
  exact (h z w x y z)
#print axioms c868_866_prove

theorem c4_665_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L665 A op) := by
  intro A op h u w x y z
  exact (h x (op y (op (op z w) u)))
#print axioms c4_665_prove

theorem c868_1238_prove : (∀ (A : Type) (op : A → A → A), L868 A op → L1238 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 (op v1 v2) v0 v0)))) (Eq.symm (h (op v0 v0) (op v0 v0) v0 v1 v2)))
  exact (Eq.symm (derived1 x (op (op y x) x) x))
#print axioms c868_1238_prove

theorem c868_1070_prove : (∀ (A : Type) (op : A → A → A), L868 A op → L1070 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 (op v1 v2) v0 v0)))) (Eq.symm (h (op v0 v0) (op v0 v0) v0 v1 v2)))
  exact (Eq.symm (derived1 x (op y (op z w)) w))
#print axioms c868_1070_prove

theorem c868_648_prove : (∀ (A : Type) (op : A → A → A), L868 A op → L648 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 (op v1 v2) v0 v0)))) (Eq.symm (h (op v0 v0) (op v0 v0) v0 v1 v2)))
  exact (Eq.symm (derived1 x y (op (op y z) w)))
#print axioms c868_648_prove

theorem c868_665_prove : (∀ (A : Type) (op : A → A → A), L868 A op → L665 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 (op v1 v2) v0 v0)))) (Eq.symm (h (op v0 v0) (op v0 v0) v0 v1 v2)))
  exact (Eq.symm (derived1 x y (op (op z w) u)))
#print axioms c868_665_prove

theorem c868_152_prove : (∀ (A : Type) (op : A → A → A), L868 A op → L152 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 (op v1 v2) v0 v0)))) (Eq.symm (h (op v0 v0) (op v0 v0) v0 v1 v2)))
  have derived4 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v0 v1 v0 v0)))) (derived1 v0 v1 (op (op v0 v0) (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived1 (op x x) x y)) (derived4 x x))))
#print axioms c868_152_prove
