import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L26 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x y) y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L163 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z y))
def L192 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) (op y z))
def L968 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z y) (op z x)))
def L2126 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y y) x) (op x z))
def L3907 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op z z)) z)
def L4014 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y z)) y)
def L4611 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x x) y) = (op (op y z) y)
def L4632 (A : Type) (op : A → A → A) := ∀ x y z : A, (op (op x y) x) = (op (op x z) y)
def L4650 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) x) = (op (op z w) y)
def L4675 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op (op x y) z) = (op (op x w) z)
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

theorem c163_4632_prove : (∀ (A : Type) (op : A → A → A), L163 A op → L4632 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op v0 (op v1 v2)) v3) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v3 v2 v1)))) (Eq.symm (h v0 (op v1 v2) (op v3 v2))))
  have derived4 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v0)))) (derived1 v0 (op v1 v0) (op v0 v0) v2))
  exact (Eq.trans (Eq.trans rfl (derived4 x y x)) (Eq.symm (Eq.trans rfl (derived4 x z y))))
#print axioms c163_4632_prove

theorem c4632_4675_prove : (∀ (A : Type) (op : A → A → A), L4632 A op → L4675 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op (op v0 v3) v2) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v2 v1)) (h v0 v2 v3))
  exact (derived2 x y z w)
#print axioms c4632_4675_prove

theorem c163_4675_prove : (∀ (A : Type) (op : A → A → A), L163 A op → L4675 A op) := fun A op h => c4632_4675_prove A op (c163_4632_prove A op h)
#print axioms c163_4675_prove

theorem c27_4675_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L4675 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y z))) (Eq.symm (Eq.trans rfl (Eq.symm (h x w z)))))
#print axioms c27_4675_prove

theorem c163_27_prove : (∀ (A : Type) (op : A → A → A), L163 A op → L27 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op v0 (op v1 v2)) v3) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v3 v2 v1)))) (Eq.symm (h v0 (op v1 v2) (op v3 v2))))
  have derived4 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v0)))) (derived1 v0 (op v1 v0) (op v0 v0) v2))
  exact (Eq.symm (derived4 x y z))
#print axioms c163_27_prove

theorem c163_4611_disprove : ¬ (∀ (A : Type) (op : A → A → A), L163 A op → L4611 A op) := by
  intro claim
  exact (by unfold L4611; decide : ¬ L4611 Bool m3) (claim Bool m3 (by unfold L163; decide))
#print axioms c163_4611_disprove

theorem c163_968_disprove : ¬ (∀ (A : Type) (op : A → A → A), L163 A op → L968 A op) := by
  intro claim
  exact (by unfold L968; decide : ¬ L968 Bool m3) (claim Bool m3 (by unfold L163; decide))
#print axioms c163_968_disprove

theorem c163_26_prove : (∀ (A : Type) (op : A → A → A), L163 A op → L26 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op v0 (op v1 v2)) v3) = v0 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) (Eq.symm (h v3 v2 v1)))) (Eq.symm (h v0 (op v1 v2) (op v3 v2))))
  have derived4 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v0)))) (derived1 v0 (op v1 v0) (op v0 v0) v2))
  exact (Eq.symm (derived4 x y y))
#print axioms c163_26_prove

theorem c163_192_disprove : ¬ (∀ (A : Type) (op : A → A → A), L163 A op → L192 A op) := by
  intro claim
  exact (by unfold L192; decide : ¬ L192 Bool m3) (claim Bool m3 (by unfold L163; decide))
#print axioms c163_192_disprove

theorem c163_4014_disprove : ¬ (∀ (A : Type) (op : A → A → A), L163 A op → L4014 A op) := by
  intro claim
  exact (by unfold L4014; decide : ¬ L4014 Bool m3) (claim Bool m3 (by unfold L163; decide))
#print axioms c163_4014_disprove

theorem c163_3907_disprove : ¬ (∀ (A : Type) (op : A → A → A), L163 A op → L3907 A op) := by
  intro claim
  exact (by unfold L3907; decide : ¬ L3907 Bool m3) (claim Bool m3 (by unfold L163; decide))
#print axioms c163_3907_disprove

theorem c163_2126_disprove : ¬ (∀ (A : Type) (op : A → A → A), L163 A op → L2126 A op) := by
  intro claim
  exact (by unfold L2126; decide : ¬ L2126 Bool m3) (claim Bool m3 (by unfold L163; decide))
#print axioms c163_2126_disprove

theorem c163_4650_disprove : ¬ (∀ (A : Type) (op : A → A → A), L163 A op → L4650 A op) := by
  intro claim
  exact (by unfold L4650; decide : ¬ L4650 Bool m3) (claim Bool m3 (by unfold L163; decide))
#print axioms c163_4650_disprove
