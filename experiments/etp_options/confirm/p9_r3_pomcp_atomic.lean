import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L12 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y z))
def L60 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z z)))
def L461 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op z (op w w))))
def L655 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op z y) z)))
def L660 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op z z) w)))
def L663 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op z w) z)))
def L664 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op z w) w)))
def L2261 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op x z))) z)
def L3731 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op x x))
def L3928 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op y y)) y)
def L3930 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op y z)) x)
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

theorem c663_3930_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L3930 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0) v0)))) (Eq.symm (h v0 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole x)) (derived1 x (op y z)))) (derived1 x x))))
#print axioms c663_3930_prove

theorem c663_4_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L4 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0) v0)))) (Eq.symm (h v0 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c663_4_prove

theorem c663_12_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L12 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0) v0)))) (Eq.symm (h v0 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x (op y z)))
#print axioms c663_12_prove

theorem c663_461_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L461 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0) v0)))) (Eq.symm (h v0 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x (op y (op z (op w w)))))
#print axioms c663_461_prove

theorem c12_2261_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L2261 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op v0 v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (Eq.symm (h x y (op x z))))) (derived1 x z))))
#print axioms c12_2261_prove

theorem c663_2261_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L2261 A op) := fun A op h => c12_2261_prove A op (c663_12_prove A op h)
#print axioms c663_2261_prove

theorem c12_660_prove : (∀ (A : Type) (op : A → A → A), L12 A op → L660 A op) := by
  intro A op h w x y z
  exact (h x y (op (op z z) w))
#print axioms c12_660_prove

theorem c663_660_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L660 A op) := fun A op h => c12_660_prove A op (c663_12_prove A op h)
#print axioms c663_660_prove

theorem c663_60_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L60 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0) v0)))) (Eq.symm (h v0 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x (op y (op z z))))
#print axioms c663_60_prove

theorem c663_3731_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L3731 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0) v0)))) (Eq.symm (h v0 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans (Eq.trans rfl (derived1 (op x z) (op x x))) (derived1 x z))))
#print axioms c663_3731_prove

theorem c663_664_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L664 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0) v0)))) (Eq.symm (h v0 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x (op y (op (op z w) w))))
#print axioms c663_664_prove

theorem c4_655_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L655 A op) := by
  intro A op h x y z
  exact (h x (op y (op (op z y) z)))
#print axioms c4_655_prove

theorem c663_655_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L655 A op) := fun A op h => c4_655_prove A op (c663_4_prove A op h)
#print axioms c663_655_prove

theorem c663_3928_prove : (∀ (A : Type) (op : A → A → A), L663 A op → L3928 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 (op (op (op v0 v0) v0) v0) v0)))) (Eq.symm (h v0 v0 v1 (op (op v0 v0) v0))))
  exact (Eq.trans (Eq.trans rfl (derived1 x y)) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (derived1 x (op y y)))) (derived1 x y))))
#print axioms c663_3928_prove
