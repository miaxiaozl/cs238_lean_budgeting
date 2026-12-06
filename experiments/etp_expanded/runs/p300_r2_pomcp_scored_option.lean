import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L5 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op y x)
def L86 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y x)))
def L90 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op z x)))
def L257 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op (op (op x x) y) x)
def L738 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op y (op (op z w) w)))
def L778 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z y) x)))
def L1160 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op z (op x w)) z))
def L2221 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op y z) w) (op y u))
def L2621 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) x)) w)
def L2628 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op (op z w) z)) x)
def L3293 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y (op z (op y y)))
def L4490 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y y)) = (op (op z x) y)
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

theorem c2628_5_prove : (∀ (A : Type) (op : A → A → A), L2628 A op → L5 A op) := by
  intro A op h x y
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v0 v1 v1 v0)))) (Eq.symm (h (op (op v0 v0) v0) v2 v0 v1)))
  have derived4 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0 v0)))) (derived1 (op v0 (op (op v0 v0) v0)) v0 v1))
  exact (Eq.symm (derived4 y x))
#print axioms c2628_5_prove

theorem c5_778_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L778 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y (op z hole))) (Eq.symm (h x (op z y))))) (congrArg (fun hole => (op y hole)) (Eq.symm (h x z)))) (Eq.symm (h x y)))))
#print axioms c5_778_prove

theorem c2628_778_prove : (∀ (A : Type) (op : A → A → A), L2628 A op → L778 A op) := fun A op h => c5_778_prove A op (c2628_5_prove A op h)
#print axioms c2628_778_prove

theorem c5_4490_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L4490 A op) := by
  intro A op h x y z
  exact (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op x hole)) (Eq.symm (h y y)))) (Eq.symm (h y x))) (Eq.symm (Eq.trans rfl (Eq.symm (h y (op z x))))))
#print axioms c5_4490_prove

theorem c2628_4490_prove : (∀ (A : Type) (op : A → A → A), L2628 A op → L4490 A op) := fun A op h => c5_4490_prove A op (c2628_5_prove A op h)
#print axioms c2628_4490_prove

theorem c5_257_prove : (∀ (A : Type) (op : A → A → A), L5 A op → L257 A op) := by
  intro A op h x y
  exact (h x (op (op x x) y))
#print axioms c5_257_prove

theorem c2628_257_prove : (∀ (A : Type) (op : A → A → A), L2628 A op → L257 A op) := fun A op h => c5_257_prove A op (c2628_5_prove A op h)
#print axioms c2628_257_prove

theorem c2628_2221_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2628 A op → L2221 A op) := by
  intro claim
  exact (by unfold L2221; decide : ¬ L2221 Bool m10) (claim Bool m10 (by unfold L2628; decide))
#print axioms c2628_2221_disprove

theorem c2628_90_prove : (∀ (A : Type) (op : A → A → A), L2628 A op → L90 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v0 v1 v1 v0)))) (Eq.symm (h (op (op v0 v0) v0) v2 v0 v1)))
  have derived4 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0 v0)))) (derived1 (op v0 (op (op v0 v0) v0)) v0 v1))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (derived4 z (op z x)))) (congrArg (fun hole => (op y hole)) (derived4 z x))) (derived4 y x))))
#print axioms c2628_90_prove

theorem c2628_86_prove : (∀ (A : Type) (op : A → A → A), L2628 A op → L86 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v2 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 hole) v2)) (Eq.symm (h v0 v1 v1 v0)))) (Eq.symm (h (op (op v0 v0) v0) v2 v0 v1)))
  have derived4 : ∀ v0 v1 : A, (op v0 v1) = v1 := fun v0 v1 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v1)) (Eq.symm (h v0 v0 v0 v0)))) (derived1 (op v0 (op (op v0 v0) v0)) v0 v1))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op y hole)) (derived4 z (op y x)))) (derived4 y (op y x))) (derived4 y x))))
#print axioms c2628_86_prove

theorem c2628_1160_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2628 A op → L1160 A op) := by
  intro claim
  exact (by unfold L1160; decide : ¬ L1160 Bool m10) (claim Bool m10 (by unfold L2628; decide))
#print axioms c2628_1160_disprove

theorem c2628_3293_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2628 A op → L3293 A op) := by
  intro claim
  exact (by unfold L3293; decide : ¬ L3293 Bool m10) (claim Bool m10 (by unfold L2628; decide))
#print axioms c2628_3293_disprove

theorem c2628_738_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2628 A op → L738 A op) := by
  intro claim
  exact (by unfold L738; decide : ¬ L738 Bool m10) (claim Bool m10 (by unfold L2628; decide))
#print axioms c2628_738_disprove

theorem c86_778_prove : (∀ (A : Type) (op : A → A → A), L86 A op → L778 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v0)))) (Eq.symm (h (op v2 v1) v0 v2)))
  have derived5 : ∀ v0 v1 v2 v3 : A, v0 = (op v1 (op v2 (op v3 v0))) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v3 v2))) (derived1 v3 (op v2 (op v3 v0)) v1))
  exact (derived5 x y z (op z y))
#print axioms c86_778_prove

theorem c90_778_prove : (∀ (A : Type) (op : A → A → A), L90 A op → L778 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 v2)))) (Eq.symm (h (op v2 v1) v0 v2)))
  have derived4 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 (op v2 v3))) = v3 := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 v2 (op v2 v3) v1))) (Eq.symm (h v3 v0 v2)))
  exact (Eq.symm (derived4 y z (op z y) x))
#print axioms c90_778_prove

theorem c2628_2621_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2628 A op → L2621 A op) := by
  intro claim
  exact (by unfold L2621; decide : ¬ L2621 Bool m10) (claim Bool m10 (by unfold L2628; decide))
#print axioms c2628_2621_disprove
