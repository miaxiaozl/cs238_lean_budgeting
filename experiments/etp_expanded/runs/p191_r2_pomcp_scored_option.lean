import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L39 (A : Type) (op : A → A → A) := ∀ x y : A, (op x x) = (op y x)
def L290 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) x)
def L317 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op y z))
def L468 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op x (op x (op y z))))
def L813 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op (op w u) z)))
def L1231 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x (op (op (op x y) y) x))
def L1946 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op y z)) (op y y))
def L2114 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y x) z) (op y w))
def L3126 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op y x) z) y) x)
def L4100 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op (op (op y z) x) x)
def L4248 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z w) y) y)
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

theorem c3126_1231_prove : (∀ (A : Type) (op : A → A → A), L3126 A op → L1231 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op (op v1 v0) v2)) v1) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op (op v1 v0) v2)) v1)) (Eq.symm (h v0 v1 v2)))) (Eq.symm (h v1 (op (op v1 v0) v2) v0)))
  have derived3 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (derived1 (op v0 v1) v0 v0))) (Eq.symm (h v1 v0 (op (op v0 (op v0 v1)) v0))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (derived3 (op (op x y) y) x))) (derived3 x x))))
#print axioms c3126_1231_prove

theorem c3126_5_prove : (∀ (A : Type) (op : A → A → A), L3126 A op → L5 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op (op v1 v0) v2)) v1) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op (op v1 v0) v2)) v1)) (Eq.symm (h v0 v1 v2)))) (Eq.symm (h v1 (op (op v1 v0) v2) v0)))
  have derived3 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (derived1 (op v0 v1) v0 v0))) (Eq.symm (h v1 v0 (op (op v0 (op v0 v1)) v0))))
  exact (Eq.symm (derived3 y x))
#print axioms c3126_5_prove

theorem c5_4248_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4248 A op) := by
  intro A op h w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h y x))) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op (op z w) y))))))
#print axioms c5_4248_prove

theorem c3126_4248_prove : (∀ (A : Type) (op : A → A → A), L3126 A op → L4248 A op) := fun A op h => c5_4248_prove A op (c3126_5_prove A op h)
#print axioms c3126_4248_prove

theorem c5_4100_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4100 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x x))) (Eq.symm (Eq.trans rfl (Eq.symm (h x (op (op y z) x))))))
#print axioms c5_4100_prove

theorem c3126_4100_prove : (∀ (A : Type) (op : A → A → A), L3126 A op → L4100 A op) := fun A op h => c5_4100_prove A op (c3126_5_prove A op h)
#print axioms c3126_4100_prove

theorem c39_4248_prove : (∀ (A : Type) (op : A → A → A), L39 A op → L4248 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (h v1 v0)) (h v1 v2))
  exact (derived1 x y (op (op z w) y))
#print axioms c39_4248_prove

theorem c3126_39_prove : (∀ (A : Type) (op : A → A → A), L3126 A op → L39 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op (op v1 v0) v2)) v1) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op (op v1 v0) v2)) v1)) (Eq.symm (h v0 v1 v2)))) (Eq.symm (h v1 (op (op v1 v0) v2) v0)))
  have derived3 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (derived1 (op v0 v1) v0 v0))) (Eq.symm (h v1 v0 (op (op v0 (op v0 v1)) v0))))
  exact (Eq.trans (Eq.trans rfl (derived3 x x)) (Eq.symm (Eq.trans rfl (derived3 y x))))
#print axioms c3126_39_prove

theorem c3126_290_prove : (∀ (A : Type) (op : A → A → A), L3126 A op → L290 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 (op (op v1 v0) v2)) v1) = v1 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op hole (op (op v1 v0) v2)) v1)) (Eq.symm (h v0 v1 v2)))) (Eq.symm (h v1 (op (op v1 v0) v2) v0)))
  have derived3 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (derived1 (op v0 v1) v0 v0))) (Eq.symm (h v1 v0 (op (op v0 (op v0 v1)) v0))))
  exact (Eq.symm (derived3 (op (op y z) x) x))
#print axioms c3126_290_prove

theorem c3126_813_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3126 A op → L813 A op) := by
  intro claim
  exact (by unfold L813; decide : ¬ L813 Bool m10) (claim Bool m10 (by unfold L3126; decide))
#print axioms c3126_813_disprove

theorem c3126_317_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3126 A op → L317 A op) := by
  intro claim
  exact (by unfold L317; decide : ¬ L317 Bool m10) (claim Bool m10 (by unfold L3126; decide))
#print axioms c3126_317_disprove

theorem c5_1231_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L1231 A op) := by
  intro A op h x y
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h x (op (op x y) y))))) (Eq.symm (h x x)))))
#print axioms c5_1231_prove

theorem c3126_1946_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3126 A op → L1946 A op) := by
  intro claim
  exact (by unfold L1946; decide : ¬ L1946 Bool m10) (claim Bool m10 (by unfold L3126; decide))
#print axioms c3126_1946_disprove

theorem c290_4100_prove : (∀ (A : Type) (op : A → A → A), L290 A op → L4100 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 : A, (op v0 v0) = v0 := fun v0 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v0)) (Eq.symm (h v0 v0 v0)))) (Eq.symm (h v0 (op v0 v0) v0)))
  exact (Eq.trans (Eq.trans rfl (derived1 x)) (Eq.symm (Eq.trans rfl (Eq.symm (h x y z)))))
#print axioms c290_4100_prove

theorem c39_4100_prove : (∀ (A : Type) (op : A → A → A), L39 A op → L4100 A op) := by
  intro A op h x y z
  exact (h x (op (op y z) x))
#print axioms c39_4100_prove

theorem c3126_2114_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3126 A op → L2114 A op) := by
  intro claim
  exact (by unfold L2114; decide : ¬ L2114 Bool m10) (claim Bool m10 (by unfold L3126; decide))
#print axioms c3126_2114_disprove

theorem c3126_468_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3126 A op → L468 A op) := by
  intro claim
  exact (by unfold L468; decide : ¬ L468 Bool m10) (claim Bool m10 (by unfold L3126; decide))
#print axioms c3126_468_disprove
