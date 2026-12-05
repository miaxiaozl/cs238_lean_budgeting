import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L65 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op x (op y x)))
def L75 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op y x)))
def L450 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op z (op y x))))
def L491 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op z (op z x))))
def L713 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op y x) x)))
def L872 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x x) (op y x)))
def L882 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op x y) (op y x)))
def L909 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y x) (op y x)))
def L972 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z y) (op w x)))
def L1315 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op (op y x) y) x))
def L2981 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) z) x)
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

theorem c5_1315_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1315 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h x (op (op y x) y))))) (Eq.symm (h x y)))))
#print axioms c5_1315_prove

theorem c5_882_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L882 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h (op y x) (op x y))))) (Eq.symm (h (op y x) y))) (Eq.symm (h x y)))))
#print axioms c5_882_prove

theorem c5_713_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L713 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op y hole))) (Eq.symm (h x (op y x))))) (Eq.symm (h (op y x) y))) (Eq.symm (h x y)))))
#print axioms c5_713_prove

theorem c5_872_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L872 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h (op y x) (op x x))))) (Eq.symm (h (op y x) y))) (Eq.symm (h x y)))))
#print axioms c5_872_prove

theorem c5_972_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L972 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h (op w x) (op z y))))) (Eq.symm (h (op w x) y))) (Eq.symm (h x w)))))
#print axioms c5_972_prove

theorem c5_491_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L491 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans (Eq.trans rfl (Eq.symm (h (op x (op z (op z x))) y))) (congrArg (fun hole => (op x hole)) (Eq.symm (h (op z x) z)))) (congrArg (fun hole => (op x hole)) (Eq.symm (h x z)))) (Eq.symm (h x x)))))
#print axioms c5_491_prove

theorem c5_450_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L450 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x (op y hole))) (Eq.symm (h (op y x) z)))) (congrArg (fun hole => (op x hole)) (Eq.symm (h (op y x) y)))) (congrArg (fun hole => (op x hole)) (Eq.symm (h x y)))) (Eq.symm (h x x)))))
#print axioms c5_450_prove

theorem c5_2981_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L2981 A op) := by
  intro A op h x y z
  exact (h x (op (op y (op z x)) z))
#print axioms c5_2981_prove
