import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L3 (A : Type) (op : A → A → A) := ∀ x : A, x = (op x x)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L1839 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x y)) (op x z))
def L1881 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y z)) (op w z))
def L1884 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op x x)) (op x x))
def L1927 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y x)) (op z x))
def L2001 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z z)) (op z y))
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

theorem c1839_1884_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1839 A op → L1884 A op) := by
  intro claim
  exact (by unfold L1884; decide : ¬ L1884 Bool m3) (claim Bool m3 (by unfold L1839; decide))
#print axioms c1839_1884_disprove

theorem c2001_1927_prove : (∀ (A : Type) (op : A → A → A), L2001 A op → L1927 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op y (op y x)) (op z x)) x x))))
#print axioms c2001_1927_prove

theorem c1839_1927_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1839 A op → L1927 A op) := by
  intro claim
  exact (by unfold L1927; decide : ¬ L1927 Bool m3) (claim Bool m3 (by unfold L1839; decide))
#print axioms c1839_1927_disprove

theorem c2001_1881_prove : (∀ (A : Type) (op : A → A → A), L2001 A op → L1881 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w w)) (Eq.symm (Eq.trans rfl (h (op (op x (op y z)) (op w z)) w w))))
#print axioms c2001_1881_prove

theorem c2001_1884_prove : (∀ (A : Type) (op : A → A → A), L2001 A op → L1884 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op y (op x x)) (op x x)) x x))))
#print axioms c2001_1884_prove

theorem c7_1881_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1881 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w w)) (Eq.symm (Eq.trans rfl (h (op (op x (op y z)) (op w z)) w w))))
#print axioms c7_1881_prove

theorem c7_1884_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1884 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op y (op x x)) (op x x)) x x))))
#print axioms c7_1884_prove

theorem c7_1927_prove : (∀ (A : Type) (op : A → A → A), L7 A op → L1927 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op y (op y x)) (op z x)) x x))))
#print axioms c7_1927_prove
