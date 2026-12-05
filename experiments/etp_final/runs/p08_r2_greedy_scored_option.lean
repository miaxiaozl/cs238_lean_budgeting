import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L6 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y y)
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L768 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op y z) w)))
def L803 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w z) z)))
def L1333 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) x) y))
def L2371 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op x y))) w)
def L2670 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x y) (op y x)) y)
def L2737 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) (op x y)) y)
def L2969 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op y z)) w) y)
def L3531 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op z x) w))
def L3906 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z z)) y)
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
