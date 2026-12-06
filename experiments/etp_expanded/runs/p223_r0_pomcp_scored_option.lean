import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L201 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w w))
def L212 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op y y)) y)
def L328 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op z x))
def L908 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op y x) (op x z)))
def L1035 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op y (op x x)) x))
def L1837 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op x (op x y)) (op x x))
def L1867 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op y z)) (op x x))
def L2486 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op (op y z) z)) z)
def L2810 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) (op z y)) z)
def L2818 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op z w)) z)
def L3884 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op y (op x z)) y)
def L4317 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y x)) = (op x (op z y))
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

theorem c2486_1867_prove : (∀ (A : Type) (op : A → A → A), L2486 A op → L1867 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v2)) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op hole v2)) v2)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h v0 (op v1 (op (op v0 v2) v2)) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v2)))) (derived1 v0 (op v1 (op (op v0 v2) v2)) v2))
  exact (Eq.symm (derived3 x (op y z) (op x x)))
#print axioms c2486_1867_prove

theorem c2486_1837_prove : (∀ (A : Type) (op : A → A → A), L2486 A op → L1837 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v2)) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op hole v2)) v2)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h v0 (op v1 (op (op v0 v2) v2)) v2)))
  have derived3 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v1 v0 v2)))) (derived1 v0 (op v1 (op (op v0 v2) v2)) v2))
  exact (Eq.symm (derived3 x (op x y) (op x x)))
#print axioms c2486_1837_prove

theorem c2486_1035_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2486 A op → L1035 A op) := by
  intro claim
  exact (by unfold L1035; decide : ¬ L1035 Bool m3) (claim Bool m3 (by unfold L2486; decide))
#print axioms c2486_1035_disprove

theorem c2486_212_prove : (∀ (A : Type) (op : A → A → A), L2486 A op → L212 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op v1 v2)) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 (op hole v2)) v2)) (Eq.symm (h v1 v0 v2)))) (Eq.symm (h v0 (op v1 (op (op v0 v2) v2)) v2)))
  exact (Eq.symm (derived1 x y y))
#print axioms c2486_212_prove

theorem c2486_2818_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2486 A op → L2818 A op) := by
  intro claim
  exact (by unfold L2818; decide : ¬ L2818 Bool m3) (claim Bool m3 (by unfold L2486; decide))
#print axioms c2486_2818_disprove

theorem c2486_3884_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2486 A op → L3884 A op) := by
  intro claim
  exact (by unfold L3884; decide : ¬ L3884 Bool m3) (claim Bool m3 (by unfold L2486; decide))
#print axioms c2486_3884_disprove

theorem c2486_2810_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2486 A op → L2810 A op) := by
  intro claim
  exact (by unfold L2810; decide : ¬ L2810 Bool m3) (claim Bool m3 (by unfold L2486; decide))
#print axioms c2486_2810_disprove

theorem c2486_201_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2486 A op → L201 A op) := by
  intro claim
  exact (by unfold L201; decide : ¬ L201 Bool m3) (claim Bool m3 (by unfold L2486; decide))
#print axioms c2486_201_disprove

theorem c2486_908_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2486 A op → L908 A op) := by
  intro claim
  exact (by unfold L908; decide : ¬ L908 Bool m3) (claim Bool m3 (by unfold L2486; decide))
#print axioms c2486_908_disprove

theorem c328_4317_prove : (∀ (A : Type) (op : A → A → A), L328 A op → L4317 A op) := by
  intro A op h x y z
  exact (Eq.symm (h x (op z y) y))
#print axioms c328_4317_prove
