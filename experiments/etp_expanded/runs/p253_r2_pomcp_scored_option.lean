import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L19 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z x))
def L198 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y z) (op w x))
def L347 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y y))
def L771 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op y w) z)))
def L864 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op x (op (op y z) (op w x)))
def L1274 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op x (op (op (op y z) w) u))
def L1879 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op x (op y z)) (op w x))
def L2029 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op y (op z w)) (op u x))
def L2512 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op x y) z)) w)
def L3080 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) y) y) z)
def L3311 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op x (op x (op z x)))
def L4137 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op x z) x) x)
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

theorem c2029_1879_prove : (∀ (A : Type) (op : A → A → A), L2029 A op → L1879 A op) := by
  intro A op h w x y z
  exact (h w z x x y)
#print axioms c2029_1879_prove

theorem c2029_198_prove : (∀ (A : Type) (op : A → A → A), L2029 A op → L198 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v0 v0 v0 v0 v0)))) (Eq.symm (h v1 v0 v2 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 (op y z) w x))
#print axioms c2029_198_prove

theorem c2029_19_prove : (∀ (A : Type) (op : A → A → A), L2029 A op → L19 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 (op v1 v2)) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole (op v1 v2))) (Eq.symm (h v0 v0 v0 v0 v0)))) (Eq.symm (h v1 v0 v2 (op v0 (op v0 v0)) v0)))
  exact (Eq.symm (derived1 y z x))
#print axioms c2029_19_prove

theorem c2029_864_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2029 A op → L864 A op) := by
  intro claim
  exact (by unfold L864; decide : ¬ L864 Bool m5) (claim Bool m5 (by unfold L2029; decide))
#print axioms c2029_864_disprove

theorem c2029_1274_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2029 A op → L1274 A op) := by
  intro claim
  exact (by unfold L1274; decide : ¬ L1274 Bool m5) (claim Bool m5 (by unfold L2029; decide))
#print axioms c2029_1274_disprove

theorem c2029_771_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2029 A op → L771 A op) := by
  intro claim
  exact (by unfold L771; decide : ¬ L771 Bool m5) (claim Bool m5 (by unfold L2029; decide))
#print axioms c2029_771_disprove

theorem c2029_2512_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2029 A op → L2512 A op) := by
  intro claim
  exact (by unfold L2512; decide : ¬ L2512 Bool m5) (claim Bool m5 (by unfold L2029; decide))
#print axioms c2029_2512_disprove

theorem c2029_347_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2029 A op → L347 A op) := by
  intro claim
  exact (by unfold L347; decide : ¬ L347 Bool m5) (claim Bool m5 (by unfold L2029; decide))
#print axioms c2029_347_disprove

theorem c2029_3311_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2029 A op → L3311 A op) := by
  intro claim
  exact (by unfold L3311; decide : ¬ L3311 Bool m5) (claim Bool m5 (by unfold L2029; decide))
#print axioms c2029_3311_disprove

theorem c2029_4137_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2029 A op → L4137 A op) := by
  intro claim
  exact (by unfold L4137; decide : ¬ L4137 Bool m5) (claim Bool m5 (by unfold L2029; decide))
#print axioms c2029_4137_disprove

theorem c2029_3080_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2029 A op → L3080 A op) := by
  intro claim
  exact (by unfold L3080; decide : ¬ L3080 Bool m5) (claim Bool m5 (by unfold L2029; decide))
#print axioms c2029_3080_disprove
