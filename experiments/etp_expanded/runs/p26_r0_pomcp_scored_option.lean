import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L4 (A : Type) (op : A → A → A) := ∀ x y : A, x = (op x y)
def L27 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) z)
def L164 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z z))
def L340 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z z))
def L1469 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op x y) (op z (op z x)))
def L1831 (A : Type) (op : A → A → A) := ∀ u v w x y z : A, x = (op (op y z) (op (op w u) v))
def L2884 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op x (op y z)) x) z)
def L3077 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op (op x y) y) x) z)
def L3753 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y x) (op y z))
def L4153 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op (op x z) w) u)
def L4193 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op z x) x) z)
def L4335 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y x)) = (op z (op w y))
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

theorem c27_3077_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L3077 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole x) z)) (Eq.symm (h x y y)))) (Eq.symm (h x x z)))))
#print axioms c27_3077_prove

theorem c2884_3753_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2884 A op → L3753 A op) := by
  intro claim
  exact (by unfold L3753; decide : ¬ L3753 Bool m12) (claim Bool m12 (by unfold L2884; decide))
#print axioms c2884_3753_disprove

theorem c2884_4335_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2884 A op → L4335 A op) := by
  intro claim
  exact (by unfold L4335; decide : ¬ L4335 Bool m12) (claim Bool m12 (by unfold L2884; decide))
#print axioms c2884_4335_disprove

theorem c2884_340_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2884 A op → L340 A op) := by
  intro claim
  exact (by unfold L340; decide : ¬ L340 Bool m12) (claim Bool m12 (by unfold L2884; decide))
#print axioms c2884_340_disprove

theorem c2884_4193_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2884 A op → L4193 A op) := by
  intro claim
  exact (by unfold L4193; decide : ¬ L4193 Bool m12) (claim Bool m12 (by unfold L2884; decide))
#print axioms c2884_4193_disprove

theorem c2884_1831_disprove : ¬ (∀ (A : Type) (op : A → A → A), L2884 A op → L1831 A op) := by
  intro claim
  exact (by unfold L1831; decide : ¬ L1831 Bool m12) (claim Bool m12 (by unfold L2884; decide))
#print axioms c2884_1831_disprove

theorem c164_1469_prove : (∀ (A : Type) (op : A → A → A), L164 A op → L1469 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v2 v2 v2)))) (Eq.symm (h v0 v1 (op v2 v2))))
  exact (Eq.symm (derived1 x y (op z (op z x))))
#print axioms c164_1469_prove

theorem c4_3077_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L3077 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole x) z)) (Eq.symm (h (op x y) y)))) (congrArg (fun hole => (op (op hole x) z)) (Eq.symm (h x y)))) (Eq.symm (h (op x x) z))) (Eq.symm (h x x)))))
#print axioms c4_3077_prove

theorem c4_4153_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L4153 A op) := by
  intro A op h u w x y z
  exact (Eq.trans (Eq.trans rfl (Eq.symm (h x y))) (Eq.symm (Eq.trans (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole w) u)) (Eq.symm (h x z)))) (congrArg (fun hole => (op hole u)) (Eq.symm (h x w)))) (Eq.symm (h x u)))))
#print axioms c4_4153_prove

theorem c27_4153_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L4153 A op) := by
  intro A op h u w x y z
  have step0 : (op (op x z) w) = (op (op (op (op x z) w) u) u) := h (op (op x z) w) u u
  have step1 : x = (op (op x z) w) := h x z w
  have step2 : (op (op (op (op (op x z) w) u) u) y) = (op x y) := congr (congrArg op (Eq.trans (Eq.symm step0) (Eq.symm step1))) rfl
  have step3 : (op (op (op x z) w) u) = (op (op (op (op (op x z) w) u) u) y) := h (op (op (op x z) w) u) u y
  exact (Eq.trans (Eq.symm step2) (Eq.symm step3))
#print axioms c27_4153_prove

theorem c164_3077_prove : (∀ (A : Type) (op : A → A → A), L164 A op → L3077 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op (op v0 v1) v2) = v0 := fun v0 v1 v2 => (Eq.trans (Eq.symm (congrArg (fun hole => (op (op v0 v1) hole)) (Eq.symm (h v2 v2 v2)))) (Eq.symm (h v0 v1 (op v2 v2))))
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (congrArg (fun hole => (op (op hole x) z)) (derived1 x y y))) (derived1 x x z))))
#print axioms c164_3077_prove

theorem c4_1469_prove : (∀ (A : Type) (op : A → A → A), L4 A op → L1469 A op) := by
  intro A op h x y z
  exact (Eq.trans rfl (Eq.symm (Eq.trans (Eq.trans rfl (Eq.symm (h (op x y) (op z (op z x))))) (Eq.symm (h x y)))))
#print axioms c4_1469_prove

theorem c27_1469_prove : (∀ (A : Type) (op : A → A → A), L27 A op → L1469 A op) := by
  intro A op h x y z
  exact (h x y (op z (op z x)))
#print axioms c27_1469_prove
