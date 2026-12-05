import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L2 (A : Type) (op : A → A → A) := ∀ x y : A, x = y
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L282 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) x) z)
def L3169 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) z) z) z)
def L3171 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y y) z) w) x)
def L3517 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op x (op (op x z) w))
def L4197 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) y) z)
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

theorem c3517_3171_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3517 A op → L3171 A op) := by
  intro claim
  exact (by unfold L3171; decide : ¬ L3171 Bool m0) (claim Bool m0 (by unfold L3517; decide))
#print axioms c3517_3171_disprove

theorem c3169_282_prove : (∀ (A : Type) (op : A → A → A), L3169 A op → L282 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h x x x)) (Eq.symm (Eq.trans rfl (h (op (op (op y y) x) z) x x))))
#print axioms c3169_282_prove

theorem c2_3171_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L3171 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w)) (Eq.symm (Eq.trans rfl (h (op (op (op (op y y) z) w) x) w))))
#print axioms c2_3171_prove

theorem c3517_4197_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3517 A op → L4197 A op) := by
  intro claim
  exact (by unfold L4197; decide : ¬ L4197 Bool m3) (claim Bool m3 (by unfold L3517; decide))
#print axioms c3517_4197_disprove

theorem c2_4197_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L4197 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h (op x y) x)) (Eq.symm (Eq.trans rfl (h (op (op (op z x) y) z) x))))
#print axioms c2_4197_prove

theorem c3169_3171_prove : (∀ (A : Type) (op : A → A → A), L3169 A op → L3171 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (h x w w)) (Eq.symm (Eq.trans rfl (h (op (op (op (op y y) z) w) x) w w))))
#print axioms c3169_3171_prove

theorem c2_282_prove : (∀ (A : Type) (op : A → A → A), L2 A op → L282 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (h (op (op (op y y) x) z) x))))
#print axioms c2_282_prove

theorem c3169_4197_prove : (∀ (A : Type) (op : A → A → A), L3169 A op → L4197 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (h (op x y) x x)) (Eq.symm (Eq.trans rfl (h (op (op (op z x) y) z) x x))))
#print axioms c3169_4197_prove

theorem c3517_282_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3517 A op → L282 A op) := by
  intro claim
  exact (by unfold L282; decide : ¬ L282 Bool m0) (claim Bool m0 (by unfold L3517; decide))
#print axioms c3517_282_disprove
