import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L7 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y z)
def L396 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) z)
def L587 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op z (op w u))))
def L2130 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) x) (op z x))
def L2577 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op z x) z)) z)
def L3233 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) w) y) y)
def L3458 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op x y) x))
def L3627 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op z z) w))
def L4002 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op x w)) z)
def L4244 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) x) z)
def L4663 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) y) = (op (op z x) y)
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
