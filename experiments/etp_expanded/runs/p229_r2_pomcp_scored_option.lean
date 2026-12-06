import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L132 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y z) z))
def L142 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op z z) x))
def L602 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op z u))))
def L988 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z z) (op z w)))
def L1192 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op z w)) x))
def L1972 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op z x)) (op w z))
def L3002 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z y)) w) x)
def L3646 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op w z) w))
def L4005 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op z (op y x)) x)
def L4455 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op (op z x) w)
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

theorem c3002_1192_prove : (∀ (A : Type) (op : A → A → A), L3002 A op → L1192 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v0 (op v0 (op v0 v0))) v0 v0 v0)))) (Eq.symm (h v0 v1 (op v0 (op v0 v0)) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (derived1 (op z (op z w)) x))) (derived1 y x))))
#print axioms c3002_1192_prove

theorem c3002_132_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3002 A op → L132 A op) := by
  intro claim
  exact (by unfold L132; decide : ¬ L132 Bool m10) (claim Bool m10 (by unfold L3002; decide))
#print axioms c3002_132_disprove

theorem c3002_142_prove : (∀ (A : Type) (op : A → A → A), L3002 A op → L142 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v0 (op v0 (op v0 v0))) v0 v0 v0)))) (Eq.symm (h v0 v1 (op v0 (op v0 v0)) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (derived1 (op z z) x))) (derived1 y x))))
#print axioms c3002_142_prove

theorem c3002_5_prove : (∀ (A : Type) (op : A → A → A), L3002 A op → L5 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v0 (op v0 (op v0 v0))) v0 v0 v0)))) (Eq.symm (h v0 v1 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 y x))
#print axioms c3002_5_prove

theorem c3002_19_prove : (∀ (A : Type) (op : A → A → A), L3002 A op → L19 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h (op v0 (op v0 (op v0 v0))) v0 v0 v0)))) (Eq.symm (h v0 v1 (op v0 (op v0 v0)) v0)))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (derived1 z x))) (derived1 y x))))
#print axioms c3002_19_prove

theorem c3002_3646_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3002 A op → L3646 A op) := by
  intro claim
  exact (by unfold L3646; decide : ¬ L3646 Bool m10) (claim Bool m10 (by unfold L3002; decide))
#print axioms c3002_3646_disprove

theorem c142_1192_prove : (∀ (A : Type) (op : A → A → A), L142 A op → L1192 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 (op hole v2))) (Eq.symm (h v1 (op (op v0 v0) v1) v0)))) (Eq.symm (h v2 v0 (op (op v0 v0) v1))))
  exact (Eq.symm (derived1 y (op z (op z w)) x))
#print axioms c142_1192_prove

theorem c3002_602_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3002 A op → L602 A op) := by
  intro claim
  exact (by unfold L602; decide : ¬ L602 Bool m10) (claim Bool m10 (by unfold L3002; decide))
#print axioms c3002_602_disprove

theorem c19_1192_prove : (∀ (A : Type) (op : A → A → A), L19 A op → L1192 A op) := by
  intro A op h w x y z
  exact (h x y (op z (op z w)))
#print axioms c19_1192_prove

theorem c3002_988_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3002 A op → L988 A op) := by
  intro claim
  exact (by unfold L988; decide : ¬ L988 Bool m10) (claim Bool m10 (by unfold L3002; decide))
#print axioms c3002_988_disprove

theorem c3002_1972_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3002 A op → L1972 A op) := by
  intro claim
  exact (by unfold L1972; decide : ¬ L1972 Bool m10) (claim Bool m10 (by unfold L3002; decide))
#print axioms c3002_1972_disprove

theorem c5_1192_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1192 A op) := by
  intro A op h w x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (Eq.symm (h x (op z (op z w)))))) (Eq.symm (h x y)))))
#print axioms c5_1192_prove

theorem c3002_4455_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3002 A op → L4455 A op) := by
  intro claim
  exact (by unfold L4455; decide : ¬ L4455 Bool m10) (claim Bool m10 (by unfold L3002; decide))
#print axioms c3002_4455_disprove

theorem c3002_4005_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3002 A op → L4005 A op) := by
  intro claim
  exact (by unfold L4005; decide : ¬ L4005 Bool m10) (claim Bool m10 (by unfold L3002; decide))
#print axioms c3002_4005_disprove
