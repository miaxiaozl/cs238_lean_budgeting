import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L444 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op y (op z z))))
def L525 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op y y))))
def L887 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op x y) (op z z)))
def L1363 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z x) w) z))
def L1754 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y y) (op (op z w) u))
def L2481 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y z) y)) y)
def L2727 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) (op z z)) w)
def L2842 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) (op w u)) y)
def L4586 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) x) = (op (op x y) z)
def L4600 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op x y) z)
def L4604 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x x) y) = (op (op x z) w)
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

theorem c4604_1363_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4604 A op → L1363 A op) := by
  intro claim
  exact (by unfold L1363; decide : ¬ L1363 Bool m0) (claim Bool m0 (by unfold L4604; decide))
#print axioms c4604_1363_disprove

theorem c4604_4586_prove : (∀ (A : Type) (op : A → A → A), L4604 A op → L4586 A op) := by
  intro A op h x y z
  exact (h z x x y)
#print axioms c4604_4586_prove

theorem c4604_4600_prove : (∀ (A : Type) (op : A → A → A), L4604 A op → L4600 A op) := by
  intro A op h x y z
  exact (h z x y y)
#print axioms c4604_4600_prove

theorem c4604_444_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4604 A op → L444 A op) := by
  intro claim
  exact (by unfold L444; decide : ¬ L444 Bool m0) (claim Bool m0 (by unfold L4604; decide))
#print axioms c4604_444_disprove

theorem c4604_887_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4604 A op → L887 A op) := by
  intro claim
  exact (by unfold L887; decide : ¬ L887 Bool m0) (claim Bool m0 (by unfold L4604; decide))
#print axioms c4604_887_disprove

theorem c4604_1754_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4604 A op → L1754 A op) := by
  intro claim
  exact (by unfold L1754; decide : ¬ L1754 Bool m0) (claim Bool m0 (by unfold L4604; decide))
#print axioms c4604_1754_disprove

theorem c4604_525_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4604 A op → L525 A op) := by
  intro claim
  exact (by unfold L525; decide : ¬ L525 Bool m0) (claim Bool m0 (by unfold L4604; decide))
#print axioms c4604_525_disprove

theorem c4604_2727_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4604 A op → L2727 A op) := by
  intro claim
  exact (by unfold L2727; decide : ¬ L2727 Bool m0) (claim Bool m0 (by unfold L4604; decide))
#print axioms c4604_2727_disprove

theorem c4604_2842_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4604 A op → L2842 A op) := by
  intro claim
  exact (by unfold L2842; decide : ¬ L2842 Bool m0) (claim Bool m0 (by unfold L4604; decide))
#print axioms c4604_2842_disprove

theorem c4604_2481_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4604 A op → L2481 A op) := by
  intro claim
  exact (by unfold L2481; decide : ¬ L2481 Bool m0) (claim Bool m0 (by unfold L4604; decide))
#print axioms c4604_2481_disprove
