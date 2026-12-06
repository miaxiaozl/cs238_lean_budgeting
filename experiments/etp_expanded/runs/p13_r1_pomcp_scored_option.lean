import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L146 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z w) x))
def L207 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x (op x y)) z)
def L1295 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op x z) x) x))
def L1332 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op y z) x) x))
def L1400 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z w) x) x))
def L1991 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z y)) (op w u))
def L2354 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op y (op z y))) w)
def L2926 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op x z)) y) w)
def L3203 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y z) y) z) z)
def L3263 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op x (op y (op y z)))
def L3510 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op (op x x) z))
def L3522 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op (op y y) y))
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

theorem c1400_1295_prove : (∀ (A : Type) (op : A → A → A), L1400 A op → L1295 A op) := by
  intro A op h x y z
  exact (h z x y x)
#print axioms c1400_1295_prove

theorem c1400_146_prove : (∀ (A : Type) (op : A → A → A), L1400 A op → L146 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op (op (op v2 v3) v1) v1) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v3 v1 (op (op v0 v0) (op (op (op v2 v3) v1) v1)) v2)))) (Eq.symm (h v0 (op (op (op v2 v3) v1) v1) v0 v0)))
  have derived4 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (derived2 v1 v2 v0 v0)))) (Eq.symm (h v0 v2 v0 v0)))
  exact (Eq.symm (derived4 y (op z w) x))
#print axioms c1400_146_prove

theorem c1400_1332_prove : (∀ (A : Type) (op : A → A → A), L1400 A op → L1332 A op) := by
  intro A op h x y z
  exact (h z x y y)
#print axioms c1400_1332_prove

theorem c1400_2926_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1400 A op → L2926 A op) := by
  intro claim
  exact (by unfold L2926; decide : ¬ L2926 Bool m5) (claim Bool m5 (by unfold L1400; decide))
#print axioms c1400_2926_disprove

theorem c1400_207_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1400 A op → L207 A op) := by
  intro claim
  exact (by unfold L207; decide : ¬ L207 Bool m5) (claim Bool m5 (by unfold L1400; decide))
#print axioms c1400_207_disprove

theorem c1400_3263_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1400 A op → L3263 A op) := by
  intro claim
  exact (by unfold L3263; decide : ¬ L3263 Bool m5) (claim Bool m5 (by unfold L1400; decide))
#print axioms c1400_3263_disprove

theorem c1400_2354_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1400 A op → L2354 A op) := by
  intro claim
  exact (by unfold L2354; decide : ¬ L2354 Bool m5) (claim Bool m5 (by unfold L1400; decide))
#print axioms c1400_2354_disprove

theorem c1400_3522_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1400 A op → L3522 A op) := by
  intro claim
  exact (by unfold L3522; decide : ¬ L3522 Bool m5) (claim Bool m5 (by unfold L1400; decide))
#print axioms c1400_3522_disprove

theorem c1400_3203_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1400 A op → L3203 A op) := by
  intro claim
  exact (by unfold L3203; decide : ¬ L3203 Bool m5) (claim Bool m5 (by unfold L1400; decide))
#print axioms c1400_3203_disprove

theorem c1400_1991_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1400 A op → L1991 A op) := by
  intro claim
  exact (by unfold L1991; decide : ¬ L1991 Bool m5) (claim Bool m5 (by unfold L1400; decide))
#print axioms c1400_1991_disprove

theorem c1400_3510_disprove : ¬ (∀ (A : Type) (op : A → A → A), L1400 A op → L3510 A op) := by
  intro claim
  exact (by unfold L3510; decide : ¬ L3510 Bool m5) (claim Bool m5 (by unfold L1400; decide))
#print axioms c1400_3510_disprove
