import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L11 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op y y))
def L267 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) y)
def L285 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) y) z)
def L644 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op x (op y (op (op y y) z)))
def L1364 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z x) w) w))
def L1716 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y x) (op (op z w) w))
def L1857 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) (op x x))
def L2071 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) z) (op x y))
def L2134 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op y y) y) (op x x))
def L3571 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op (op z y) z))
def L4453 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op (op z x) y)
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

theorem c644_1857_prove : (∀ (A : Type) (op : A → A → A), L644 A op → L1857 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v1 v1) v0)))) (Eq.symm (h v0 v1 (op (op (op v1 v1) (op v1 v1)) v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op x x))) (derived1 x (op y y)))) (derived1 x (op x x)))))
#print axioms c644_1857_prove

theorem c644_267_prove : (∀ (A : Type) (op : A → A → A), L644 A op → L267 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v1 v1) v0)))) (Eq.symm (h v0 v1 (op (op (op v1 v1) (op v1 v1)) v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole y)) (derived1 (op x y) z))) (derived1 (op x y) y)) (derived1 x y))))
#print axioms c644_267_prove

theorem c267_2071_prove : (∀ (A : Type) (op : A → A → A), L267 A op → L2071 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 v1)))) (Eq.symm (h (op v0 v2) v1 v2)))
  have derived5 : ∀ v0 v1 v2 v3 : A, v0 = (op (op (op v0 v1) v2) v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 (op (op v0 v1) v2) v1 v3))
  exact (derived5 x y z (op x y))
#print axioms c267_2071_prove

theorem c644_2071_prove : (∀ (A : Type) (op : A → A → A), L644 A op → L2071 A op) := fun A op h => c267_2071_prove A op (c644_267_prove A op h)
#print axioms c644_2071_prove

theorem c644_11_prove : (∀ (A : Type) (op : A → A → A), L644 A op → L11 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v1 v1) v0)))) (Eq.symm (h v0 v1 (op (op (op v1 v1) (op v1 v1)) v0))))
  exact (Eq.symm (derived1 x (op y y)))
#print axioms c644_11_prove

theorem c644_4453_disprove : ¬ (∀ (A : Type) (op : A → A → A), L644 A op → L4453 A op) := by
  intro claim
  exact (by unfold L4453; decide : ¬ L4453 Bool m12) (claim Bool m12 (by unfold L644; decide))
#print axioms c644_4453_disprove

theorem c644_4_prove : (∀ (A : Type) (op : A → A → A), L644 A op → L4 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v0 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 (op v1 v1) v0)))) (Eq.symm (h v0 v1 (op (op (op v1 v1) (op v1 v1)) v0))))
  exact (Eq.symm (derived1 x y))
#print axioms c644_4_prove

theorem c644_3571_disprove : ¬ (∀ (A : Type) (op : A → A → A), L644 A op → L3571 A op) := by
  intro claim
  exact (by unfold L3571; decide : ¬ L3571 Bool m12) (claim Bool m12 (by unfold L644; decide))
#print axioms c644_3571_disprove

theorem c644_2134_disprove : ¬ (∀ (A : Type) (op : A → A → A), L644 A op → L2134 A op) := by
  intro claim
  exact (by unfold L2134; decide : ¬ L2134 Bool m12) (claim Bool m12 (by unfold L644; decide))
#print axioms c644_2134_disprove

theorem c644_285_disprove : ¬ (∀ (A : Type) (op : A → A → A), L644 A op → L285 A op) := by
  intro claim
  exact (by unfold L285; decide : ¬ L285 Bool m12) (claim Bool m12 (by unfold L644; decide))
#print axioms c644_285_disprove

theorem c644_1716_disprove : ¬ (∀ (A : Type) (op : A → A → A), L644 A op → L1716 A op) := by
  intro claim
  exact (by unfold L1716; decide : ¬ L1716 Bool m12) (claim Bool m12 (by unfold L644; decide))
#print axioms c644_1716_disprove

theorem c4_1857_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1857 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op hole (op x x))) (Eq.symm (h x (op y y))))) (Eq.symm (h x (op x x))))))
#print axioms c4_1857_prove

theorem c644_1364_disprove : ¬ (∀ (A : Type) (op : A → A → A), L644 A op → L1364 A op) := by
  intro claim
  exact (by unfold L1364; decide : ¬ L1364 Bool m12) (claim Bool m12 (by unfold L644; decide))
#print axioms c644_1364_disprove
