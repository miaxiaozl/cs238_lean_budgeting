import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L133 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op y z) w))
def L346 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y x))
def L394 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) x)
def L1806 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w x) x))
def L1845 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x y)) (op z z))
def L2220 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) w) (op y w))
def L2683 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op z y)) x)
def L2857 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op x y)) y) z)
def L3789 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z x) (op y x))
def L3859 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z w) (op u w))
def L4672 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op x y) w)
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

theorem c3859_4672_prove : (∀ (A : Type) (op : A → A → A), L3859 A op → L4672 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 (op x y) z (op x y) w)
#print axioms c3859_4672_prove

theorem c3859_3789_prove : (∀ (A : Type) (op : A → A → A), L3859 A op → L3789 A op) := by
  intro A op h x y z
  exact (h y x x y z)
#print axioms c3859_3789_prove

theorem c3859_346_prove : (∀ (A : Type) (op : A → A → A), L3859 A op → L346 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y z (op y x))
#print axioms c3859_346_prove

theorem c3859_394_prove : (∀ (A : Type) (op : A → A → A), L3859 A op → L394 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y (op z x) x)
#print axioms c3859_394_prove

theorem c3859_44_prove : (∀ (A : Type) (op : A → A → A), L3859 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v0 v1 v0))) (Eq.symm (h v0 v0 v2 v3 v0)))
  exact (derived1 x y y z)
#print axioms c3859_44_prove

theorem c3859_2683_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3859 A op → L2683 A op) := by
  intro claim
  exact (by unfold L2683; decide : ¬ L2683 Bool m0) (claim Bool m0 (by unfold L3859; decide))
#print axioms c3859_2683_disprove

theorem c44_3789_prove : (∀ (A : Type) (op : A → A → A), L44 A op → L3789 A op) := by
  intro A op h x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (h v1 v2 v3))
  exact (derived3 x y (op z x) (op y x))
#print axioms c44_3789_prove

theorem c3859_2857_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3859 A op → L2857 A op) := by
  intro claim
  exact (by unfold L2857; decide : ¬ L2857 Bool m0) (claim Bool m0 (by unfold L3859; decide))
#print axioms c3859_2857_disprove

theorem c346_3789_prove : (∀ (A : Type) (op : A → A → A), L346 A op → L3789 A op) := by
  intro A op h x y z
  exact (h x y (op z x))
#print axioms c346_3789_prove

theorem c3859_1806_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3859 A op → L1806 A op) := by
  intro claim
  exact (by unfold L1806; decide : ¬ L1806 Bool m0) (claim Bool m0 (by unfold L3859; decide))
#print axioms c3859_1806_disprove

theorem c3859_2220_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3859 A op → L2220 A op) := by
  intro claim
  exact (by unfold L2220; decide : ¬ L2220 Bool m0) (claim Bool m0 (by unfold L3859; decide))
#print axioms c3859_2220_disprove

theorem c3859_133_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3859 A op → L133 A op) := by
  intro claim
  exact (by unfold L133; decide : ¬ L133 Bool m0) (claim Bool m0 (by unfold L3859; decide))
#print axioms c3859_133_disprove

theorem c346_4672_prove : (∀ (A : Type) (op : A → A → A), L346 A op → L4672 A op) := by
  intro A op h w x y z
  have derived3 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v2)) = (op (op v2 v1) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v3)))) (Eq.symm (h (op v2 v1) v3 v0)))
  have derived5 : ∀ v0 v1 v2 : A, (op v0 v1) = (op (op v0 v1) v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (derived3 v0 v1 v0 v2))
  exact (Eq.trans (Eq.trans rfl (Eq.symm (derived5 x y z))) (Eq.symm (Eq.trans rfl (Eq.symm (derived5 x y w)))))
#print axioms c346_4672_prove

theorem c394_3789_prove : (∀ (A : Type) (op : A → A → A), L394 A op → L3789 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op (op v2 v0) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op v2 v0) v0 v3))
  exact (derived6 x y z (op y x))
#print axioms c394_3789_prove

theorem c3859_1845_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3859 A op → L1845 A op) := by
  intro claim
  exact (by unfold L1845; decide : ¬ L1845 Bool m0) (claim Bool m0 (by unfold L3859; decide))
#print axioms c3859_1845_disprove
