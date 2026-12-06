import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L154 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) (op y y))
def L155 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op y z))
def L577 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z (op y z))))
def L662 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op y (op (op z w) y)))
def L714 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y (op y (op (op y x) y)))
def L1639 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x x) (op (op y y) z))
def L2052 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) x) (op x z))
def L2433 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z (op w w))) w)
def L3193 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) y) x) x)
def L3919 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x (op x y)) z)
def L4313 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x (op x y)) = (op z (op w u))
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

theorem c1639_154_prove : (∀ (A : Type) (op : A → A → A), L1639 A op → L154 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x (op y y)))
#print axioms c1639_154_prove

theorem c1639_4313_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1639 A op → L4313 A op) := by
  intro claim
  exact (by unfold L4313; decide : ¬ L4313 Bool m3) (claim Bool m3 (by unfold L1639; decide))
#print axioms c1639_4313_disprove

theorem c1639_155_prove : (∀ (A : Type) (op : A → A → A), L1639 A op → L155 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x (op y z)))
#print axioms c1639_155_prove

theorem c1639_24_prove : (∀ (A : Type) (op : A → A → A), L1639 A op → L24 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op (op v0 v0) v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v0) hole)) (Eq.symm (h v1 v0 v0)))) (Eq.symm (h v0 v1 (op (op v0 v0) v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c1639_24_prove

theorem c1639_577_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1639 A op → L577 A op) := by
  intro claim
  exact (by unfold L577; decide : ¬ L577 Bool m3) (claim Bool m3 (by unfold L1639; decide))
#print axioms c1639_577_disprove

theorem c1639_2433_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1639 A op → L2433 A op) := by
  intro claim
  exact (by unfold L2433; decide : ¬ L2433 Bool m3) (claim Bool m3 (by unfold L1639; decide))
#print axioms c1639_2433_disprove

theorem c1639_714_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1639 A op → L714 A op) := by
  intro claim
  exact (by unfold L714; decide : ¬ L714 Bool m3) (claim Bool m3 (by unfold L1639; decide))
#print axioms c1639_714_disprove

theorem c1639_3193_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1639 A op → L3193 A op) := by
  intro claim
  exact (by unfold L3193; decide : ¬ L3193 Bool m3) (claim Bool m3 (by unfold L1639; decide))
#print axioms c1639_3193_disprove

theorem c1639_662_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1639 A op → L662 A op) := by
  intro claim
  exact (by unfold L662; decide : ¬ L662 Bool m3) (claim Bool m3 (by unfold L1639; decide))
#print axioms c1639_662_disprove

theorem c1639_2052_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1639 A op → L2052 A op) := by
  intro claim
  exact (by unfold L2052; decide : ¬ L2052 Bool m3) (claim Bool m3 (by unfold L1639; decide))
#print axioms c1639_2052_disprove

theorem c1639_3919_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1639 A op → L3919 A op) := by
  intro claim
  exact (by unfold L3919; decide : ¬ L3919 Bool m3) (claim Bool m3 (by unfold L1639; decide))
#print axioms c1639_3919_disprove
