import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L209 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y x)) y)
def L830 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op x y) (op z z)))
def L1404 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op (op (op z w) x) u))
def L1825 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y z) (op (op w w) u))
def L2105 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) y) (op z z))
def L2275 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y (op z x))) z)
def L2327 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y (op y (op x x))) x)
def L2509 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op x y) z)) x)
def L2608 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z z) y)) w)
def L4365 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op y (op z w))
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

theorem c830_1825_disprove : ¬ (∀ (A : Type) (op : A → A → A), L830 A op → L1825 A op) := by
  intro claim
  exact (by unfold L1825; decide : ¬ L1825 Bool m12) (claim Bool m12 (by unfold L830; decide))
#print axioms c830_1825_disprove

theorem c830_2608_disprove : ¬ (∀ (A : Type) (op : A → A → A), L830 A op → L2608 A op) := by
  intro claim
  exact (by unfold L2608; decide : ¬ L2608 Bool m12) (claim Bool m12 (by unfold L830; decide))
#print axioms c830_2608_disprove

theorem c830_4365_disprove : ¬ (∀ (A : Type) (op : A → A → A), L830 A op → L4365 A op) := by
  intro claim
  exact (by unfold L4365; decide : ¬ L4365 Bool m12) (claim Bool m12 (by unfold L830; decide))
#print axioms c830_4365_disprove

theorem c830_2105_disprove : ¬ (∀ (A : Type) (op : A → A → A), L830 A op → L2105 A op) := by
  intro claim
  exact (by unfold L2105; decide : ¬ L2105 Bool m12) (claim Bool m12 (by unfold L830; decide))
#print axioms c830_2105_disprove

theorem c830_2327_disprove : ¬ (∀ (A : Type) (op : A → A → A), L830 A op → L2327 A op) := by
  intro claim
  exact (by unfold L2327; decide : ¬ L2327 Bool m12) (claim Bool m12 (by unfold L830; decide))
#print axioms c830_2327_disprove

theorem c830_2509_disprove : ¬ (∀ (A : Type) (op : A → A → A), L830 A op → L2509 A op) := by
  intro claim
  exact (by unfold L2509; decide : ¬ L2509 Bool m12) (claim Bool m12 (by unfold L830; decide))
#print axioms c830_2509_disprove

theorem c830_1404_disprove : ¬ (∀ (A : Type) (op : A → A → A), L830 A op → L1404 A op) := by
  intro claim
  exact (by unfold L1404; decide : ¬ L1404 Bool m12) (claim Bool m12 (by unfold L830; decide))
#print axioms c830_1404_disprove

theorem c4_2275_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2275 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (Eq.symm (h x (op y (op z x)))))) (Eq.symm (h x z)))))
#print axioms c4_2275_prove

theorem c27_2275_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L2275 A op) := by
  intro A op h x y z
  exact (h x (op y (op z x)) z)
#print axioms c27_2275_prove
