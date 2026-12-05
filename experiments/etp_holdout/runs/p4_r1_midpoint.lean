import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L393 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y z) w)
def L2999 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z y)) z) y)
def L3665 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op (op x y) (op x y))
def L4016 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op y z)) w)
def L4506 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op x x) x)
def L4685 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op z y) w)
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

theorem c4016_393_prove : (∀ (A : Type) (op : A → A → A), L4016 A op → L393 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (h w x y w)) (h w (op w (op y w)) w w)) (Eq.symm (Eq.trans rfl (h w (op y z) w w))))
#print axioms c4016_393_prove

theorem c2999_4506_prove : (∀ (A : Type) (op : A → A → A), L2999 A op → L4506 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h (op x (op y z)) x x)) (Eq.symm (Eq.trans rfl (h (op (op x x) x) x x))))
#print axioms c2999_4506_prove

theorem c393_3665_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L3665 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (Eq.symm (h (op x y) x x y)))))
#print axioms c393_3665_prove

theorem c4016_3665_prove : (∀ (A : Type) (op : A → A → A), L4016 A op → L3665 A op) := fun A op h => c393_3665_prove A op (c4016_393_prove A op h)
#print axioms c4016_3665_prove

theorem c2999_393_prove : (∀ (A : Type) (op : A → A → A), L2999 A op → L393 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h (op x y) w w)) (Eq.symm (Eq.trans rfl (h (op (op y z) w) w w))))
#print axioms c2999_393_prove

theorem c2999_3665_prove : (∀ (A : Type) (op : A → A → A), L2999 A op → L3665 A op) := fun A op h => c393_3665_prove A op (c2999_393_prove A op h)
#print axioms c2999_3665_prove

theorem c4016_4685_prove : (∀ (A : Type) (op : A → A → A), L4016 A op → L4685 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (h w (op x y) z w)) (h w (op w (op z w)) w w)) (Eq.symm (Eq.trans rfl (h w (op z y) w w))))
#print axioms c4016_4685_prove

theorem c7_4506_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4506 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h (op x (op y z)) x x)) (Eq.symm (Eq.trans rfl (h (op (op x x) x) x x))))
#print axioms c7_4506_prove

theorem c7_3665_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L3665 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op (op x y) (op x y)) x x))))
#print axioms c7_3665_prove

theorem c2999_4685_prove : (∀ (A : Type) (op : A → A → A), L2999 A op → L4685 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h (op (op x y) z) w w)) (Eq.symm (Eq.trans rfl (h (op (op z y) w) w w))))
#print axioms c2999_4685_prove

theorem c7_4685_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L4685 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h (op (op x y) z) w w)) (Eq.symm (Eq.trans rfl (h (op (op z y) w) w w))))
#print axioms c7_4685_prove

theorem c393_4685_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L4685 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h w (op x y) z y)) (Eq.symm rfl))
#print axioms c393_4685_prove

theorem c393_4506_prove : (∀ (A : Type) (op : A → A → A), L393 A op → L4506 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (h x x (op y z) x)) (h x (op (op y z) x) x x)) (Eq.symm rfl))
#print axioms c393_4506_prove

theorem c4016_4506_prove : (∀ (A : Type) (op : A → A → A), L4016 A op → L4506 A op) := fun A op h => c393_4506_prove A op (c4016_393_prove A op h)
#print axioms c4016_4506_prove
