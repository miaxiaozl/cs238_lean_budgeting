import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L49 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op y x)))
def L52 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y (op x x)))
def L162 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z x))
def L263 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) y) x)
def L616 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op x (op (op x y) x)))
def L822 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op x y) (op x x)))
def L832 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y x) (op x x)))
def L1441 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) (op x (op x x)))
def L1650 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op x z) x))
def L1660 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op y z) x))
def L1837 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x y)) (op x x))
def L2043 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) y) (op y x))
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

theorem c162_1837_prove : (∀ (A : Type) (op : A → A → A), L162 A op → L1837 A op) := by
  intro A op h x y
  exact (h x (op x y) x)
#print axioms c162_1837_prove

theorem c162_1650_prove : (∀ (A : Type) (op : A → A → A), L162 A op → L1650 A op) := by
  intro A op h x y z
  exact (h x y (op x z))
#print axioms c162_1650_prove

theorem c52_832_prove : (∀ (A : Type) (op : A → A → A), L52 A op → L832 A op) := by
  intro A op h x y
  exact (h x (op y x))
#print axioms c52_832_prove

theorem c49_616_prove : (∀ (A : Type) (op : A → A → A), L49 A op → L616 A op) := by
  intro A op h x y
  exact (h x (op x y))
#print axioms c49_616_prove

theorem c162_1660_prove : (∀ (A : Type) (op : A → A → A), L162 A op → L1660 A op) := by
  intro A op h x y z
  exact (h x y (op y z))
#print axioms c162_1660_prove
