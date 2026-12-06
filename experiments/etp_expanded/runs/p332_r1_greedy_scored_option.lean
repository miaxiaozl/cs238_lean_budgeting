import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L30 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) z)
def L292 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) z)
def L678 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op y x) z)))
def L1522 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op x (op z y)))
def L2110 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) z) (op x w))
def L2321 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op z z))) w)
def L2497 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op (op x x) y)) y)
def L3591 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x z) y))
def L4129 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x y) x) z)
def L4332 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op z (op y z))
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
