import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L312 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op x x))
def L315 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y (op y x))
def L351 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op z y))
def L355 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op w y))
def L3495 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op (op z y) x))
def L3744 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x z) (op w y))
def L3837 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op x y))
def L3842 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op y y))
def L3847 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op z y))
def L3857 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) (op u y))
def L4296 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op y (op z y))
def L4420 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op x y)) = (op (op z y) y)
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

theorem c355_3847_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L3847 A op) := by
  intro A op h w x y z
  exact (h z x y (op z w))
#print axioms c355_3847_prove

theorem c351_4296_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L4296 A op) := by
  intro A op h x y z
  have step0 : (op z y) = (op x (op x y)) := h z y x
  have step1 : (op x y) = (op x (op x y)) := h x y x
  have step2 : (op x (op z y)) = (op x (op x y)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step1))
  have step3 : (op x (op x (op z y))) = (op x (op x y)) := congr (congrArg op rfl) (Eq.trans step2 (Eq.symm step1))
  have step4 : (op y (op z y)) = (op x (op x (op z y))) := h y (op z y) x
  exact (Eq.trans (Eq.symm step3) (Eq.symm step4))
#print axioms c351_4296_prove

theorem c351_3744_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L3744 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v3 (op v3 v1) v2))
  exact (derived6 x y (op x z) w)
#print axioms c351_3744_prove

theorem c355_312_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L312 A op) := by
  intro A op h x y
  exact (h x x x y)
#print axioms c355_312_prove

theorem c351_4420_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L4420 A op) := by
  intro A op h x y z
  exact (Eq.symm (h (op z y) y x))
#print axioms c351_4420_prove

theorem c351_3495_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L3495 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v3 (op v3 v1) v2))
  exact (derived6 x x y (op z y))
#print axioms c351_3495_prove

theorem c355_3842_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L3842 A op) := by
  intro A op h w x y z
  exact (h y x y (op z w))
#print axioms c355_3842_prove

theorem c355_4420_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L4420 A op) := by
  intro A op h x y z
  exact (Eq.symm (h x (op z y) y x))
#print axioms c355_4420_prove

theorem c355_3495_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L3495 A op) := by
  intro A op h x y z
  exact (h (op z y) x x y)
#print axioms c355_3495_prove

theorem c351_3842_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L3842 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v3 (op v3 v1) v2))
  exact (derived6 x y (op z w) y)
#print axioms c351_3842_prove

theorem c351_3847_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L3847 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v3 (op v3 v1) v2))
  exact (derived6 x y (op z w) z)
#print axioms c351_3847_prove

theorem c355_3744_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L3744 A op) := by
  intro A op h w x y z
  exact (h w x y (op x z))
#print axioms c355_3744_prove

theorem c355_3857_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L3857 A op) := by
  intro A op h u w x y z
  exact (h u x y (op z w))
#print axioms c355_3857_prove

theorem c351_3857_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L3857 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v3 (op v3 v1) v2))
  exact (derived6 x y (op z w) u)
#print axioms c351_3857_prove

theorem c351_312_prove : (∀ (A : Type) (op : A → A → A), L351 A op → L312 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v3 (op v3 v1) v2))
  exact (derived6 x x y x)
#print axioms c351_312_prove

theorem c355_4296_prove : (∀ (A : Type) (op : A → A → A), L355 A op → L4296 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 (op v4 v2)) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (h v1 v0 v2 v0)) (h v4 v0 v2 v3))
  exact (derived3 x x y y z)
#print axioms c355_4296_prove
