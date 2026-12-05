import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L44 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y z)
def L337 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y z))
def L389 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y y) z)
def L600 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w (op z z))))
def L759 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op y x) z)))
def L797 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w y) y)))
def L1823 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op (op w w) z))
def L2454 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op x y) z)) z)
def L2742 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y y) (op x z)) w)
def L2808 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op z y)) x)
def L2954 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y y)) z) z)
def L3970 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op y (op y z)) w)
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

theorem c3970_337_prove : (∀ (A : Type) (op : A → A → A), L3970 A op → L337 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v1 (op v1 v0)) v3 v2))
  exact (derived8 x y y (op y z))
#print axioms c3970_337_prove

theorem c3970_389_prove : (∀ (A : Type) (op : A → A → A), L3970 A op → L389 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v1 (op v1 v0)) v3 v2))
  exact (derived8 x y (op y y) z)
#print axioms c3970_389_prove

theorem c3970_44_prove : (∀ (A : Type) (op : A → A → A), L3970 A op → L44 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v1 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v3 v0 v1 v0))) (derived1 (op v1 (op v1 v0)) v3 v2))
  exact (derived8 x y y z)
#print axioms c3970_44_prove

theorem c3970_2808_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3970 A op → L2808 A op) := by
  intro claim
  exact (by unfold L2808; decide : ¬ L2808 Bool m0) (claim Bool m0 (by unfold L3970; decide))
#print axioms c3970_2808_disprove

theorem c3970_759_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3970 A op → L759 A op) := by
  intro claim
  exact (by unfold L759; decide : ¬ L759 Bool m0) (claim Bool m0 (by unfold L3970; decide))
#print axioms c3970_759_disprove

theorem c3970_600_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3970 A op → L600 A op) := by
  intro claim
  exact (by unfold L600; decide : ¬ L600 Bool m0) (claim Bool m0 (by unfold L3970; decide))
#print axioms c3970_600_disprove

theorem c3970_1823_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3970 A op → L1823 A op) := by
  intro claim
  exact (by unfold L1823; decide : ¬ L1823 Bool m0) (claim Bool m0 (by unfold L3970; decide))
#print axioms c3970_1823_disprove

theorem c3970_797_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3970 A op → L797 A op) := by
  intro claim
  exact (by unfold L797; decide : ¬ L797 Bool m0) (claim Bool m0 (by unfold L3970; decide))
#print axioms c3970_797_disprove

theorem c3970_2954_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3970 A op → L2954 A op) := by
  intro claim
  exact (by unfold L2954; decide : ¬ L2954 Bool m0) (claim Bool m0 (by unfold L3970; decide))
#print axioms c3970_2954_disprove

theorem c3970_2742_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3970 A op → L2742 A op) := by
  intro claim
  exact (by unfold L2742; decide : ¬ L2742 Bool m0) (claim Bool m0 (by unfold L3970; decide))
#print axioms c3970_2742_disprove

theorem c3970_2454_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3970 A op → L2454 A op) := by
  intro claim
  exact (by unfold L2454; decide : ¬ L2454 Bool m0) (claim Bool m0 (by unfold L3970; decide))
#print axioms c3970_2454_disprove
