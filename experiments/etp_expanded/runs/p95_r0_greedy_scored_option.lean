import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L24 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x x) y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L51 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op x (op y z)))
def L167 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op y x) (op x y))
def L381 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op x z) y)
def L741 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op x x) y)))
def L1646 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op x x) z))
def L1928 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y x)) (op z y))
def L2821 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w x)) x)
def L3176 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) x) x) x)
def L3196 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op (op y z) y) x) w)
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

theorem c51_1928_disprove : ¬ (∀ (A : Type) (op : A → A → A), L51 A op → L1928 A op) := by
  intro claim
  exact (by unfold L1928; decide : ¬ L1928 Bool m12) (claim Bool m12 (by unfold L51; decide))
#print axioms c51_1928_disprove

theorem c51_3176_disprove : ¬ (∀ (A : Type) (op : A → A → A), L51 A op → L3176 A op) := by
  intro claim
  exact (by unfold L3176; decide : ¬ L3176 Bool m12) (claim Bool m12 (by unfold L51; decide))
#print axioms c51_3176_disprove

theorem c51_2821_disprove : ¬ (∀ (A : Type) (op : A → A → A), L51 A op → L2821 A op) := by
  intro claim
  exact (by unfold L2821; decide : ¬ L2821 Bool m12) (claim Bool m12 (by unfold L51; decide))
#print axioms c51_2821_disprove

theorem c51_3196_disprove : ¬ (∀ (A : Type) (op : A → A → A), L51 A op → L3196 A op) := by
  intro claim
  exact (by unfold L3196; decide : ¬ L3196 Bool m12) (claim Bool m12 (by unfold L51; decide))
#print axioms c51_3196_disprove

theorem c51_167_disprove : ¬ (∀ (A : Type) (op : A → A → A), L51 A op → L167 A op) := by
  intro claim
  exact (by unfold L167; decide : ¬ L167 Bool m12) (claim Bool m12 (by unfold L51; decide))
#print axioms c51_167_disprove

theorem c51_741_disprove : ¬ (∀ (A : Type) (op : A → A → A), L51 A op → L741 A op) := by
  intro claim
  exact (by unfold L741; decide : ¬ L741 Bool m12) (claim Bool m12 (by unfold L51; decide))
#print axioms c51_741_disprove

theorem c4_381_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L381 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (Eq.symm (h x z)))) (Eq.symm (h x y)))))
#print axioms c4_381_prove

theorem c27_1646_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1646 A op) := by
  intro A op h x y z
  exact (h x y (op (op x x) z))
#print axioms c27_1646_prove

theorem c4_1646_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1646 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op (op x x) z)))) (Eq.symm (h x y)))))
#print axioms c4_1646_prove

theorem c24_1646_prove : (∀ (A : Type) (op : A → A → A), L24 A op → L1646 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = (op v0 v0) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 (op v0 v0))))) (Eq.symm (h (op v0 v0) v1)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op x y) hole)) (Eq.symm (h x z)))) (congrArg (fun hole => (op hole x)) (derived1 x y))) (Eq.symm (h x x)))))
#print axioms c24_1646_prove
