import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L37 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) w)
def L175 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op z w))
def L703 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op x x) x)))
def L1977 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op z y)) (op x z))
def L2575 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) z)) x)
def L2829 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w y)) w)
def L3037 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) z) w)
def L3739 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) (op z x))
def L4473 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y y)) = (op (op x y) y)
def L4653 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op (op x y) x) = (op (op z w) u)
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
