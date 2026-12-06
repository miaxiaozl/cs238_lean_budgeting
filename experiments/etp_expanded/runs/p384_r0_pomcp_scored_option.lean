import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L20 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z y))
def L807 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w w) y)))
def L812 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w u) y)))
def L1172 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z (op y z)) y))
def L1224 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op x x) x) y))
def L2154 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) z) (op z z))
def L2227 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op w x))
def L2870 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y x)) z) z)
def L4104 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y z) y) x)
def L4439 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op x z) y)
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
