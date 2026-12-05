import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L107 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y y) x))
def L302 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) x)
def L3097 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op x y) z) w) x)
def L4195 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) y) x)
def L4243 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) x) y)
def L4433 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op y x)) = (op (op x x) y)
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

theorem c4243_3097_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4243 A op → L3097 A op) := by
  intro claim
  exact (by unfold L3097; decide : ¬ L3097 Bool m0) (claim Bool m0 (by unfold L4243; decide))
#print axioms c4243_3097_disprove

theorem c4243_107_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4243 A op → L107 A op) := by
  intro claim
  exact (by unfold L107; decide : ¬ L107 Bool m0) (claim Bool m0 (by unfold L4243; decide))
#print axioms c4243_107_disprove

theorem c4195_107_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4195 A op → L107 A op) := by
  intro claim
  exact (by unfold L107; decide : ¬ L107 Bool m0) (claim Bool m0 (by unfold L4195; decide))
#print axioms c4195_107_disprove

theorem c4195_3097_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4195 A op → L3097 A op) := by
  intro claim
  exact (by unfold L3097; decide : ¬ L3097 Bool m0) (claim Bool m0 (by unfold L4195; decide))
#print axioms c4195_3097_disprove

theorem c4243_4433_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4243 A op → L4433 A op) := by
  intro claim
  exact (by unfold L4433; decide : ¬ L4433 Bool m5) (claim Bool m5 (by unfold L4243; decide))
#print axioms c4243_4433_disprove

theorem c302_3097_prove : (∀ (A : Type) (op : A → A → A), L302 A op → L3097 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (Eq.symm (h w x (op x y) z)))))
#print axioms c302_3097_prove

theorem c5_3097_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L3097 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans rfl (Eq.symm (h x (op (op (op x y) z) w))))))
#print axioms c5_3097_prove

theorem c5_107_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L107 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (h x x)) (Eq.symm (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h x (op y y)))))))
#print axioms c5_107_prove
