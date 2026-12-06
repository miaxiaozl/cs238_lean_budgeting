import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L158 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op x z))
def L673 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op (op x z) y)))
def L1527 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y y) (op y (op x z)))
def L1667 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op z x) w))
def L1676 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x y) (op (op z w) x))
def L2666 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x y) (op x z)) y)
def L2944 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op y x)) z) z)
def L3105 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op (op y x) x) y) x)
def L3412 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op z (op y (op w u)))
def L3461 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op x (op (op y x) x))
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

theorem c2666_673_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2666 A op → L673 A op) := by
  intro claim
  exact (by unfold L673; decide : ¬ L673 Bool m12) (claim Bool m12 (by unfold L2666; decide))
#print axioms c2666_673_disprove

theorem c2666_1527_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2666 A op → L1527 A op) := by
  intro claim
  exact (by unfold L1527; decide : ¬ L1527 Bool m12) (claim Bool m12 (by unfold L2666; decide))
#print axioms c2666_1527_disprove

theorem c2666_2944_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2666 A op → L2944 A op) := by
  intro claim
  exact (by unfold L2944; decide : ¬ L2944 Bool m12) (claim Bool m12 (by unfold L2666; decide))
#print axioms c2666_2944_disprove

theorem c2666_3105_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2666 A op → L3105 A op) := by
  intro claim
  exact (by unfold L3105; decide : ¬ L3105 Bool m12) (claim Bool m12 (by unfold L2666; decide))
#print axioms c2666_3105_disprove

theorem c2666_3412_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2666 A op → L3412 A op) := by
  intro claim
  exact (by unfold L3412; decide : ¬ L3412 Bool m12) (claim Bool m12 (by unfold L2666; decide))
#print axioms c2666_3412_disprove

theorem c158_1667_prove : (∀ (A : Type) (op : A → A → A), L158 A op → L1667 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op (op v0 v1) v2)) = (op v0 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v0 v1) v2))) (Eq.symm (h v0 v1 v0)))) (Eq.symm (h (op v0 v1) (op v0 v0) v2)))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v0 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0)))) (derived1 v0 v1 (op v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (derived3 (op x y) (op (op z x) w)))) (Eq.symm (h x y y)))))
#print axioms c158_1667_prove

theorem c158_1676_prove : (∀ (A : Type) (op : A → A → A), L158 A op → L1676 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op (op v0 v1) v2)) = (op v0 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v0 v1) v2))) (Eq.symm (h v0 v1 v0)))) (Eq.symm (h (op v0 v1) (op v0 v0) v2)))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v0 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0)))) (derived1 v0 v1 (op v0 v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (derived3 (op x y) (op (op z w) x)))) (Eq.symm (h x y y)))))
#print axioms c158_1676_prove

theorem c4_1676_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1676 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op (op z w) x)))) (Eq.symm (h x y)))))
#print axioms c4_1676_prove

theorem c4_3461_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3461 A op) := by
  intro A op h x y
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op (op y x) x))))))
#print axioms c4_3461_prove

theorem c27_3461_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L3461 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v2 v0)))) (Eq.symm (h (op v0 v2) v0 v1)))
  exact (derived1 x x (op (op y x) x))
#print axioms c27_3461_prove

theorem c158_3461_prove : (∀ (A : Type) (op : A → A → A), L158 A op → L3461 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op (op v0 v1) v2)) = (op v0 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op (op v0 v1) v2))) (Eq.symm (h v0 v1 v0)))) (Eq.symm (h (op v0 v1) (op v0 v0) v2)))
  have derived3 : ∀ v0 v1 : A, (op v0 v0) = (op v0 v1) := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v0)))) (derived1 v0 v1 (op v0 v0)))
  exact (derived3 x (op (op y x) x))
#print axioms c158_3461_prove

theorem c27_1676_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1676 A op) := by
  intro A op h w x y z
  exact (h x y (op (op z w) x))
#print axioms c27_1676_prove

theorem c4_1667_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1667 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op (op z x) w)))) (Eq.symm (h x y)))))
#print axioms c4_1667_prove

theorem c27_1667_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1667 A op) := by
  intro A op h w x y z
  exact (h x y (op (op z x) w))
#print axioms c27_1667_prove
