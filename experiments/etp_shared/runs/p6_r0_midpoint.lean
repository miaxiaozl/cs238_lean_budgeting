import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L348 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y z))
def L353 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z w))
def L3628 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op z w) x))
def L3779 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) (op z w))
def L3846 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op z x))
def L3851 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op w x))
def L3852 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) (op w y))
def L4329 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op z (op x w))
def L4404 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op (op x z) w)
def L4544 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op z y) x)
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

theorem c3851_4544_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L4544 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived8 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v2))) (derived1 (op v2 v3) (op v3 v0) v4))
  exact (derived8 x (op y z) z y x)
#print axioms c3851_4544_prove

theorem c353_4544_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L4544 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x (op y z) (op z y) x)
#print axioms c353_4544_prove

theorem c3851_353_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L353 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op (op w w) (op w x)) := h w x y w
  have step1 : (op w x) = (op (op w w) (op w w)) := h w w x w
  have step2 : (op w z) = (op (op w w) (op w w)) := h w w z w
  have step3 : (op (op w w) (op w x)) = (op (op w w) (op w z)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op z (op z w)) = (op (op w w) (op w z)) := h w z (op z w) w
  exact (Eq.trans (Eq.trans step0 step3) (Eq.symm step4))
#print axioms c3851_353_prove

theorem c3851_3846_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L3846 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived8 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v2))) (derived1 (op v2 v3) (op v3 v0) v4))
  exact (derived8 x y z w (op z x))
#print axioms c3851_3846_prove

theorem c3851_4329_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L4329 A op) := by
  intro A op h w x y z
  have step0 : (op x (op y x)) = (op (op w w) (op w x)) := h w x (op y x) w
  have step1 : (op w z) = (op (op w w) (op w w)) := h w w z w
  have step2 : (op w x) = (op (op w w) (op w w)) := h w w x w
  have step3 : (op (op w w) (op w z)) = (op (op w w) (op w x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op z (op x w)) = (op (op w w) (op w z)) := h w z (op x w) w
  exact (Eq.trans (Eq.trans step0 (Eq.symm step3)) (Eq.symm step4))
#print axioms c3851_4329_prove

theorem c46_3846_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3846 A op) := by
  intro A op h w x y z
  exact (h (op z x) x y (op z w))
#print axioms c46_3846_prove

theorem c3851_3628_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L3628 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op (op w w) (op w x)) := h w x y w
  have step1 : (op w x) = (op (op w w) (op w w)) := h w w x w
  have step2 : (op w z) = (op (op w w) (op w w)) := h w w z w
  have step3 : (op (op w w) (op w x)) = (op (op w w) (op w z)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op z (op (op z w) x)) = (op (op w w) (op w z)) := h w z (op (op z w) x) w
  exact (Eq.trans (Eq.trans step0 step3) (Eq.symm step4))
#print axioms c3851_3628_prove

theorem c44_3852_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3852 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z w) (op w y))
#print axioms c44_3852_prove

theorem c3851_4404_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L4404 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived8 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v2))) (derived1 (op v2 v3) (op v3 v0) v4))
  exact (derived8 x (op x y) x z w)
#print axioms c3851_4404_prove

theorem c3851_3852_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L3852 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v0)))
  have derived8 : ∀ v0 v1 v2 v3 v4 : A, (op v0 v1) = (op (op v2 v3) v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v2))) (derived1 (op v2 v3) (op v3 v0) v4))
  exact (derived8 x y z w (op w y))
#print axioms c3851_3852_prove

theorem c46_3628_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L3628 A op) := by
  intro A op h w x y z
  exact (h (op (op z w) x) x y z)
#print axioms c46_3628_prove

theorem c3851_46_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L46 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op (op w w) (op w x)) := h w x y w
  have step1 : (op w z) = (op (op w w) (op w w)) := h w w z w
  have step2 : (op w x) = (op (op w w) (op w w)) := h w w x w
  have step3 : (op (op w w) (op w z)) = (op (op w w) (op w x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op z w) = (op (op w w) (op w z)) := h w z w w
  exact (Eq.trans (Eq.trans step0 (Eq.symm step3)) (Eq.symm step4))
#print axioms c3851_46_prove

theorem c44_3846_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3846 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z w) (op z x))
#print axioms c44_3846_prove

theorem c44_3628_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3628 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op (op z w) x))
#print axioms c44_3628_prove

theorem c46_4544_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4544 A op) := by
  intro A op h x y z
  exact (h x x (op y z) (op z y))
#print axioms c46_4544_prove

theorem c44_4404_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L4404 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x (op x y) (op x z) w)
#print axioms c44_4404_prove

theorem c44_3779_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3779 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op y z) (op z w))
#print axioms c44_3779_prove

theorem c3851_348_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L348 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op x x) (op x x)) := h x x y x
  have step1 : (op x x) = (op (op x x) (op x x)) := h x x x x
  have step2 : (op x z) = (op (op x x) (op x x)) := h x x z x
  have step3 : (op (op x x) (op x x)) = (op (op x x) (op x z)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op z (op y z)) = (op (op x x) (op x z)) := h x z (op y z) x
  exact (Eq.trans (Eq.trans step0 step3) (Eq.symm step4))
#print axioms c3851_348_prove

theorem c353_4404_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L4404 A op) := by
  intro A op h w x y z
  exact (Eq.symm (h y (op x z) w x))
#print axioms c353_4404_prove

theorem c44_348_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L348 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y z (op y z))
#print axioms c44_348_prove

theorem c353_4329_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L4329 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x (op y x) z (op x w))
#print axioms c353_4329_prove

theorem c353_3628_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L3628 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z (op (op z w) x))
#print axioms c353_3628_prove

theorem c353_348_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L348 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z (op y z))
#print axioms c353_348_prove

theorem c46_4404_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4404 A op) := by
  intro A op h w x y z
  exact (h w x (op x y) (op x z))
#print axioms c46_4404_prove

theorem c353_3779_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L3779 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y (op y z) (op z w))
#print axioms c353_3779_prove

theorem c3851_3779_prove : (∀ (A : Type) (op : A → A → A), L3851 A op → L3779 A op) := fun A op h => c353_3779_prove A op (c3851_353_prove A op h)
#print axioms c3851_3779_prove
