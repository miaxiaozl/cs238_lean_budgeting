import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L34 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y z) x)
def L234 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) x)
def L336 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op y (op y y))
def L530 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op y (op z (op z z))))
def L1656 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op (op y x) z))
def L1909 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x z)) (op y y))
def L2713 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y x) (op y z)) y)
def L2982 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op z x)) z) y)
def L3144 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y y) x) y) z)
def L4382 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op (op x y) x)
def L4386 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op (op y x) y)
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

theorem c234_4382_prove : (∀ (A : Type) (op : A → A → A), L234 A op → L4382 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 (op v0 v1)) v2) v3) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v3)) (Eq.symm (h (op (op v0 (op v0 v1)) v2) v0 v1)))) (Eq.symm (h v3 (op v0 (op v0 v1)) v2)))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (derived1 v0 v0 v0 v1))
  exact (Eq.trans (Eq.trans (Eq.trans rfl (derived2 x (op x x))) (derived2 x x)) (Eq.symm (Eq.trans rfl (derived2 (op x y) x))))
#print axioms c234_4382_prove

theorem c234_34_prove : (∀ (A : Type) (op : A → A → A), L234 A op → L34 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 (op v0 v1)) v2) v3) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v3)) (Eq.symm (h (op (op v0 (op v0 v1)) v2) v0 v1)))) (Eq.symm (h v3 (op v0 (op v0 v1)) v2)))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (derived1 v0 v0 v0 v1))
  exact (Eq.symm (derived2 (op y z) x))
#print axioms c234_34_prove

theorem c234_4386_disprove : ¬ (∀ (A : Type) (op : A → A → A), L234 A op → L4386 A op) := by
  intro claim
  exact (by unfold L4386; decide : ¬ L4386 Bool m10) (claim Bool m10 (by unfold L234; decide))
#print axioms c234_4386_disprove

theorem c234_5_prove : (∀ (A : Type) (op : A → A → A), L234 A op → L5 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 (op v0 v1)) v2) v3) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v3)) (Eq.symm (h (op (op v0 (op v0 v1)) v2) v0 v1)))) (Eq.symm (h v3 (op v0 (op v0 v1)) v2)))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (derived1 v0 v0 v0 v1))
  exact (Eq.symm (derived2 y x))
#print axioms c234_5_prove

theorem c234_336_prove : (∀ (A : Type) (op : A → A → A), L234 A op → L336 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 (op v0 v1)) v2) v3) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v3)) (Eq.symm (h (op (op v0 (op v0 v1)) v2) v0 v1)))) (Eq.symm (h v3 (op v0 (op v0 v1)) v2)))
  have derived2 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (derived1 v0 v0 v0 v1))
  exact (Eq.trans (Eq.trans rfl (derived2 x y)) (Eq.symm (Eq.trans (Eq.trans rfl (derived2 y (op y y))) (derived2 y y))))
#print axioms c234_336_prove

theorem c234_1909_disprove : ¬ (∀ (A : Type) (op : A → A → A), L234 A op → L1909 A op) := by
  intro claim
  exact (by unfold L1909; decide : ¬ L1909 Bool m10) (claim Bool m10 (by unfold L234; decide))
#print axioms c234_1909_disprove

theorem c234_2982_disprove : ¬ (∀ (A : Type) (op : A → A → A), L234 A op → L2982 A op) := by
  intro claim
  exact (by unfold L2982; decide : ¬ L2982 Bool m10) (claim Bool m10 (by unfold L234; decide))
#print axioms c234_2982_disprove

theorem c234_1656_disprove : ¬ (∀ (A : Type) (op : A → A → A), L234 A op → L1656 A op) := by
  intro claim
  exact (by unfold L1656; decide : ¬ L1656 Bool m10) (claim Bool m10 (by unfold L234; decide))
#print axioms c234_1656_disprove

theorem c34_4382_prove : (∀ (A : Type) (op : A → A → A), L34 A op → L4382 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v1 (op v0 v0) v0)))
  exact (Eq.trans (Eq.trans (Eq.trans rfl (derived1 x (op x x))) (derived1 x x)) (Eq.symm (Eq.trans rfl (Eq.symm (h x x y)))))
#print axioms c34_4382_prove

theorem c234_3144_disprove : ¬ (∀ (A : Type) (op : A → A → A), L234 A op → L3144 A op) := by
  intro claim
  exact (by unfold L3144; decide : ¬ L3144 Bool m10) (claim Bool m10 (by unfold L234; decide))
#print axioms c234_3144_disprove

theorem c234_2713_disprove : ¬ (∀ (A : Type) (op : A → A → A), L234 A op → L2713 A op) := by
  intro claim
  exact (by unfold L2713; decide : ¬ L2713 Bool m10) (claim Bool m10 (by unfold L234; decide))
#print axioms c234_2713_disprove

theorem c234_530_disprove : ¬ (∀ (A : Type) (op : A → A → A), L234 A op → L530 A op) := by
  intro claim
  exact (by unfold L530; decide : ¬ L530 Bool m10) (claim Bool m10 (by unfold L234; decide))
#print axioms c234_530_disprove
