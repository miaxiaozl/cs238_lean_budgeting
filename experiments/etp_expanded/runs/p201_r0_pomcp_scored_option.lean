import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L61 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z w)))
def L135 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z x) y))
def L554 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op x x))))
def L855 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y z) (op x w)))
def L863 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y z) (op z w)))
def L1135 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y (op z y)) z))
def L1232 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op x y) y) y))
def L1524 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y y) (op x (op z w)))
def L3615 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op (op y w) u))
def L4123 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x x) z) x)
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

theorem c855_1135_disprove : ¬ (∀ (A : Type) (op : A → A → A), L855 A op → L1135 A op) := by
  intro claim
  exact (by unfold L1135; decide : ¬ L1135 Bool m12) (claim Bool m12 (by unfold L855; decide))
#print axioms c855_1135_disprove

theorem c855_554_disprove : ¬ (∀ (A : Type) (op : A → A → A), L855 A op → L554 A op) := by
  intro claim
  exact (by unfold L554; decide : ¬ L554 Bool m12) (claim Bool m12 (by unfold L855; decide))
#print axioms c855_554_disprove

theorem c12_863_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L863 A op) := by
  intro A op h w x y z
  exact (h x (op y z) (op z w))
#print axioms c12_863_prove

theorem c855_863_prove : (∀ (A : Type) (op : A → A → A), L855 A op → L863 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op v0 v2))) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole (op v0 v2)))) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) (op v1 v0)))))
  have derived5 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 (op v1 v2) v0 v0))) (Eq.symm (h (op (op v1 v2) v0) v0 v1 v2)))
  exact (Eq.symm (derived5 x (op y z) (op z w)))
#print axioms c855_863_prove

theorem c855_12_prove : (∀ (A : Type) (op : A → A → A), L855 A op → L12 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op v0 v2))) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole (op v0 v2)))) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) (op v1 v0)))))
  have derived5 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 (op v1 v2) v0 v0))) (Eq.symm (h (op (op v1 v2) v0) v0 v1 v2)))
  exact (Eq.symm (derived5 x y z))
#print axioms c855_12_prove

theorem c12_1232_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L1232 A op) := by
  intro A op h x y
  exact (h x (op (op x y) y) y)
#print axioms c12_1232_prove

theorem c855_1232_prove : (∀ (A : Type) (op : A → A → A), L855 A op → L1232 A op) := fun A op h => c12_1232_prove A op (c855_12_prove A op h)
#print axioms c855_1232_prove

theorem c12_4123_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L4123 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (derived1 (op x x) z))) (derived1 (op x x) x)) (derived1 x x))))
#print axioms c12_4123_prove

theorem c855_4123_prove : (∀ (A : Type) (op : A → A → A), L855 A op → L4123 A op) := fun A op h => c12_4123_prove A op (c855_12_prove A op h)
#print axioms c855_4123_prove

theorem c855_61_prove : (∀ (A : Type) (op : A → A → A), L855 A op → L61 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op v0 v2))) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole (op v0 v2)))) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h v2 v0 v1 (op (op v0 v0) (op v1 v0)))))
  have derived5 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 (op v1 v2) v0 v0))) (Eq.symm (h (op (op v1 v2) v0) v0 v1 v2)))
  exact (Eq.symm (derived5 x y (op z w)))
#print axioms c855_61_prove

theorem c855_3615_disprove : ¬ (∀ (A : Type) (op : A → A → A), L855 A op → L3615 A op) := by
  intro claim
  exact (by unfold L3615; decide : ¬ L3615 Bool m12) (claim Bool m12 (by unfold L855; decide))
#print axioms c855_3615_disprove

theorem c61_4123_prove : (∀ (A : Type) (op : A → A → A), L61 A op → L4123 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0 v0)))) (Eq.symm (h (op v0 v0) v0 v1 v0)))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (derived1 (op x x) z))) (derived1 (op x x) x)) (derived1 x x))))
#print axioms c61_4123_prove

theorem c855_1524_disprove : ¬ (∀ (A : Type) (op : A → A → A), L855 A op → L1524 A op) := by
  intro claim
  exact (by unfold L1524; decide : ¬ L1524 Bool m12) (claim Bool m12 (by unfold L855; decide))
#print axioms c855_1524_disprove

theorem c855_135_disprove : ¬ (∀ (A : Type) (op : A → A → A), L855 A op → L135 A op) := by
  intro claim
  exact (by unfold L135; decide : ¬ L135 Bool m12) (claim Bool m12 (by unfold L855; decide))
#print axioms c855_135_disprove
