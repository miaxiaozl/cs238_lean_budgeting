import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L337 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y z))
def L346 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y x))
def L353 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z w))
def L409 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) w)
def L611 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op u w))))
def L775 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z x) y)))
def L794 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w x) w)))
def L1499 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op x y)))
def L1891 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x x)) (op z y))
def L4060 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w u)) y)
def L4427 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op (op z w) x)
def L4546 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op z y) z)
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

theorem c409_1499_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L1499 A op) := by
  intro claim
  exact (by unfold L1499; decide : ¬ L1499 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_1499_disprove

theorem c409_794_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L794 A op) := by
  intro claim
  exact (by unfold L794; decide : ¬ L794 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_794_disprove

theorem c409_775_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L775 A op) := by
  intro claim
  exact (by unfold L775; decide : ¬ L775 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_775_disprove

theorem c409_611_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L611 A op) := by
  intro claim
  exact (by unfold L611; decide : ¬ L611 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_611_disprove

theorem c409_1891_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L1891 A op) := by
  intro claim
  exact (by unfold L1891; decide : ¬ L1891 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_1891_disprove

theorem c409_4546_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L4546 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x (op y z) (op z y) z)
#print axioms c409_4546_prove

theorem c409_4427_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L4427 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x (op x y) (op z w) x)
#print axioms c409_4427_prove

theorem c409_4060_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L4060 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y (op z (op w u)) y)
#print axioms c409_4060_prove
