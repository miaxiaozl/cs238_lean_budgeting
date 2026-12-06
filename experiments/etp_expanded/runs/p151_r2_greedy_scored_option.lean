import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L119 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x y) z))
def L187 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op x y))
def L259 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) y) z)
def L560 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op y z))))
def L1110 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op (op y (op x x)) y))
def L1814 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w y) w))
def L2656 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x x) (op y z)) y)
def L3155 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) y) z) x)
def L3929 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op y y)) z)
def L3941 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x (op z y)) w)
def L4194 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z x) x) w)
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

theorem c2656_560_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2656 A op → L560 A op) := by
  intro claim
  exact (by unfold L560; decide : ¬ L560 Bool m12) (claim Bool m12 (by unfold L2656; decide))
#print axioms c2656_560_disprove

theorem c2656_119_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2656 A op → L119 A op) := by
  intro claim
  exact (by unfold L119; decide : ¬ L119 Bool m12) (claim Bool m12 (by unfold L2656; decide))
#print axioms c2656_119_disprove

theorem c2656_187_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2656 A op → L187 A op) := by
  intro claim
  exact (by unfold L187; decide : ¬ L187 Bool m12) (claim Bool m12 (by unfold L2656; decide))
#print axioms c2656_187_disprove

theorem c2656_1814_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2656 A op → L1814 A op) := by
  intro claim
  exact (by unfold L1814; decide : ¬ L1814 Bool m12) (claim Bool m12 (by unfold L2656; decide))
#print axioms c2656_1814_disprove

theorem c2656_1110_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2656 A op → L1110 A op) := by
  intro claim
  exact (by unfold L1110; decide : ¬ L1110 Bool m12) (claim Bool m12 (by unfold L2656; decide))
#print axioms c2656_1110_disprove

theorem c2656_4194_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2656 A op → L4194 A op) := by
  intro claim
  exact (by unfold L4194; decide : ¬ L4194 Bool m12) (claim Bool m12 (by unfold L2656; decide))
#print axioms c2656_4194_disprove

theorem c2656_3155_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2656 A op → L3155 A op) := by
  intro claim
  exact (by unfold L3155; decide : ¬ L3155 Bool m12) (claim Bool m12 (by unfold L2656; decide))
#print axioms c2656_3155_disprove

theorem c4_3941_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3941 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole w)) (Eq.symm (h x (op z y))))) (Eq.symm (h x w)))))
#print axioms c4_3941_prove
