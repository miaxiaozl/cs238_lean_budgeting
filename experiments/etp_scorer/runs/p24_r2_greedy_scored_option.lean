import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L28 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) x)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L290 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) x)
def L2613 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z z) w)) x)
def L2675 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op y z)) x)
def L2728 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op z w)) x)
def L2826 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w y)) x)
def L2919 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x z)) x) x)
def L2973 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) x) x)
def L2990 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z y)) x) x)
def L3007 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z z)) x) x)
def L3122 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) x) x)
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

theorem c34_2826_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2826 A op) := by
  intro A op h w x y z
  exact (h x (op y z) (op w y))
#print axioms c34_2826_prove

theorem c28_2919_prove : (∀ (A : Type) (op : A → A → A), L28 A op → L2919 A op) := by
  intro A op h x y z
  exact (h x (op y (op x z)))
#print axioms c28_2919_prove

theorem c34_3122_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L3122 A op) := by
  intro A op h x y z
  exact (h x (op (op y x) z) x)
#print axioms c34_3122_prove

theorem c290_2919_prove : (∀ (A : Type) (op : A → A → A), L290 A op → L2919 A op) := by
  intro A op h x y z
  exact (h x y (op x z))
#print axioms c290_2919_prove

theorem c28_3007_prove : (∀ (A : Type) (op : A → A → A), L28 A op → L3007 A op) := by
  intro A op h x y z
  exact (h x (op y (op z z)))
#print axioms c28_3007_prove

theorem c28_3122_prove : (∀ (A : Type) (op : A → A → A), L28 A op → L3122 A op) := by
  intro A op h x y z
  exact (h x (op (op y x) z))
#print axioms c28_3122_prove

theorem c34_2613_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2613 A op) := by
  intro A op h w x y z
  exact (h x y (op (op z z) w))
#print axioms c34_2613_prove

theorem c290_3122_prove : (∀ (A : Type) (op : A → A → A), L290 A op → L3122 A op) := by
  intro A op h x y z
  exact (h x (op y x) z)
#print axioms c290_3122_prove

theorem c34_2919_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2919 A op) := by
  intro A op h x y z
  exact (h x (op y (op x z)) x)
#print axioms c34_2919_prove

theorem c34_3007_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L3007 A op) := by
  intro A op h x y z
  exact (h x (op y (op z z)) x)
#print axioms c34_3007_prove

theorem c34_2728_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2728 A op) := by
  intro A op h w x y z
  exact (h x (op y x) (op z w))
#print axioms c34_2728_prove

theorem c34_2990_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2990 A op) := by
  intro A op h x y z
  exact (h x (op y (op z y)) x)
#print axioms c34_2990_prove

theorem c34_2675_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L2675 A op) := by
  intro A op h x y z
  exact (h x (op x y) (op y z))
#print axioms c34_2675_prove

theorem c290_2990_prove : (∀ (A : Type) (op : A → A → A), L290 A op → L2990 A op) := by
  intro A op h x y z
  exact (h x y (op z y))
#print axioms c290_2990_prove

theorem c290_3007_prove : (∀ (A : Type) (op : A → A → A), L290 A op → L3007 A op) := by
  intro A op h x y z
  exact (h x y (op z z))
#print axioms c290_3007_prove

theorem c28_2990_prove : (∀ (A : Type) (op : A → A → A), L28 A op → L2990 A op) := by
  intro A op h x y z
  exact (h x (op y (op z y)))
#print axioms c28_2990_prove
