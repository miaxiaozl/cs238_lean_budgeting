import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L96 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op w z)))
def L216 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) z)
def L1057 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op (op y (op z x)) z))
def L1773 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op (op y x) y))
def L2009 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z w)) (op x x))
def L2226 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op z u))
def L2482 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y z) y)) z)
def L2551 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op (op y z) x)) y)
def L2783 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op x w)) y)
def L4474 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op x y) z)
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

theorem c1057_216_prove : (∀ (A : Type) (op : A → A → A), L1057 A op → L216 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op v2 (op v0 v1)))) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole (op v2 (op v0 v1))))) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v0 v1 (op v2 (op v0 v1)))))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v0 v1))))) (derived1 v0 v1 (op v0 (op (op v0 v1) v1))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (derived2 x (op y z)))) (derived2 x z))))
#print axioms c1057_216_prove

theorem c216_2482_prove : (∀ (A : Type) (op : A → A → A), L216 A op → L2482 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h v0 (op v1 (op v0 v2)) v2)))
  exact (Eq.symm (derived1 x (op (op y z) y) z))
#print axioms c216_2482_prove

theorem c1057_2482_prove : (∀ (A : Type) (op : A → A → A), L1057 A op → L2482 A op) := fun A op h => c216_2482_prove A op (c1057_216_prove A op h)
#print axioms c1057_2482_prove

theorem c4_2482_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L2482 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole z)) (Eq.symm (h x (op (op y z) y))))) (Eq.symm (h x z)))))
#print axioms c4_2482_prove

theorem c1057_27_prove : (∀ (A : Type) (op : A → A → A), L1057 A op → L27 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op v2 (op v0 v1)))) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole (op v2 (op v0 v1))))) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v0 v1 (op v2 (op v0 v1)))))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v0 v1))))) (derived1 v0 v1 (op v0 (op (op v0 v1) v1))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (derived2 (op x y) z)) (derived2 x y))))
#print axioms c1057_27_prove

theorem c1057_4474_prove : (∀ (A : Type) (op : A → A → A), L1057 A op → L4474 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op v2 (op v0 v1)))) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole (op v2 (op v0 v1))))) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v0 v1 (op v2 (op v0 v1)))))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v0 v1))))) (derived1 v0 v1 (op v0 (op (op v0 v1) v1))))
  exact (Eq.trans (Eq.trans rfl (derived2 x (op y y))) (Eq.symm (Eq.trans (Eq.trans rfl (derived2 (op x y) z)) (derived2 x y))))
#print axioms c1057_4474_prove

theorem c1057_4_prove : (∀ (A : Type) (op : A → A → A), L1057 A op → L4 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 (op v2 (op v0 v1)))) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole (op v2 (op v0 v1))))) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h v0 v1 (op v2 (op v0 v1)))))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v0 (op v0 v1))))) (derived1 v0 v1 (op v0 (op (op v0 v1) v1))))
  exact (Eq.symm (derived2 x y))
#print axioms c1057_4_prove

theorem c4_4474_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L4474 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x (op y y)))) (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) z))) (Eq.symm (h x y)))))
#print axioms c4_4474_prove

theorem c1057_2009_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1057 A op → L2009 A op) := by
  intro claim
  exact (by unfold L2009; decide : ¬ L2009 Bool m12) (claim Bool m12 (by unfold L1057; decide))
#print axioms c1057_2009_disprove

theorem c27_2482_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L2482 A op) := by
  intro A op h x y z
  exact (h x (op (op y z) y) z)
#print axioms c27_2482_prove

theorem c1057_2226_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1057 A op → L2226 A op) := by
  intro claim
  exact (by unfold L2226; decide : ¬ L2226 Bool m12) (claim Bool m12 (by unfold L1057; decide))
#print axioms c1057_2226_disprove

theorem c1057_96_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1057 A op → L96 A op) := by
  intro claim
  exact (by unfold L96; decide : ¬ L96 Bool m12) (claim Bool m12 (by unfold L1057; decide))
#print axioms c1057_96_disprove

theorem c1057_2783_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1057 A op → L2783 A op) := by
  intro claim
  exact (by unfold L2783; decide : ¬ L2783 Bool m12) (claim Bool m12 (by unfold L1057; decide))
#print axioms c1057_2783_disprove

theorem c1057_1773_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1057 A op → L1773 A op) := by
  intro claim
  exact (by unfold L1773; decide : ¬ L1773 Bool m12) (claim Bool m12 (by unfold L1057; decide))
#print axioms c1057_1773_disprove

theorem c1057_2551_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1057 A op → L2551 A op) := by
  intro claim
  exact (by unfold L2551; decide : ¬ L2551 Bool m12) (claim Bool m12 (by unfold L1057; decide))
#print axioms c1057_2551_disprove
