import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L41 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x x) = (op y z)
def L291 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y z) x) y)
def L344 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op x z))
def L348 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y z))
def L779 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z y) y)))
def L1394 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op (op (op z z) z) w))
def L2323 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op y (op x (op z w))) y)
def L2824 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y z) (op w x)) w)
def L3502 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x x) = (op y (op (op z z) w))
def L3588 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op (op x y) z))
def L3623 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op (op z y) w))
def L4238 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op (op z z) w) y)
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

theorem c3623_348_prove : (∀ (A : Type) (op : A → A → A), L3623 A op → L348 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v0 v4))))) (Eq.symm (h (op (op (op v0 v4) v2) v0) v3 v4 v0)))
  exact (Eq.symm (derived2 z y z x y))
#print axioms c3623_348_prove

theorem c348_3502_prove : (∀ (A : Type) (op : A → A → A), L348 A op → L3502 A op) := by
  intro A op h w x y z
  have step0 : (op x x) = (op x (op x x)) := h x x x
  have step1 : (op x x) = (op w (op x w)) := h x x w
  have step2 : (op w x) = (op w (op x w)) := h w x w
  have step3 : (op x (op x x)) = (op x (op w x)) := congr (congrArg op rfl) (Eq.trans step1 (Eq.symm step2))
  have step4 : (op (op z z) w) = (op x (op w x)) := h (op z z) w x
  have step5 : (op (op z z) w) = (op w (op w w)) := h (op z z) w w
  have step6 : (op w w) = (op w (op w w)) := h w w w
  have step7 : (op (op z z) w) = (op z (op w z)) := h (op z z) w z
  have step8 : (op z z) = (op w (op z w)) := h z z w
  have step9 : (op w z) = (op w (op z w)) := h w z w
  have step10 : (op z (op z z)) = (op z (op w z)) := congr (congrArg op rfl) (Eq.trans step8 (Eq.symm step9))
  have step11 : (op z z) = (op z (op z z)) := h z z z
  have step12 : (op (op (op z z) w) w) = (op (op z z) w) := congr (congrArg op (Eq.trans (Eq.trans step7 (Eq.symm step10)) (Eq.symm step11))) rfl
  have step13 : (op w (op w w)) = (op w (op (op (op z z) w) w)) := congr (congrArg op rfl) (Eq.trans (Eq.trans step6 (Eq.symm step5)) (Eq.symm step12))
  have step14 : (op y (op (op z z) w)) = (op w (op (op (op z z) w) w)) := h y (op (op z z) w) w
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step3) (Eq.symm step4)) step5) step13) (Eq.symm step14))
#print axioms c348_3502_prove

theorem c3623_3502_prove : (∀ (A : Type) (op : A → A → A), L3623 A op → L3502 A op) := fun A op h => c348_3502_prove A op (c3623_348_prove A op h)
#print axioms c3623_3502_prove

theorem c348_4238_prove : (∀ (A : Type) (op : A → A → A), L348 A op → L4238 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op (op z z) w))
#print axioms c348_4238_prove

theorem c3623_4238_prove : (∀ (A : Type) (op : A → A → A), L3623 A op → L4238 A op) := fun A op h => c348_4238_prove A op (c3623_348_prove A op h)
#print axioms c3623_4238_prove

theorem c348_3588_prove : (∀ (A : Type) (op : A → A → A), L348 A op → L3588 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived7 : ∀ v0 v1 v2 v3 : A, (op v0 (op v1 v0)) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (derived1 v3 v0 v1))) (Eq.symm (h v2 v3 v0)))
  exact (Eq.symm (derived7 z (op x y) x y))
#print axioms c348_3588_prove

theorem c3623_3588_prove : (∀ (A : Type) (op : A → A → A), L3623 A op → L3588 A op) := fun A op h => c348_3588_prove A op (c3623_348_prove A op h)
#print axioms c3623_3588_prove

theorem c3623_41_prove : (∀ (A : Type) (op : A → A → A), L3623 A op → L41 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v0 v4))))) (Eq.symm (h (op (op (op v0 v4) v2) v0) v3 v4 v0)))
  have derived8 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (derived2 v0 (op v0 v1) v0 v2 v3))
  exact (derived8 x x y z)
#print axioms c3623_41_prove

theorem c3623_344_prove : (∀ (A : Type) (op : A → A → A), L3623 A op → L344 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 (op v0 v4))))) (Eq.symm (h (op (op (op v0 v4) v2) v0) v3 v4 v0)))
  exact (Eq.symm (derived2 z x z x y))
#print axioms c3623_344_prove

theorem c3623_291_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3623 A op → L291 A op) := by
  intro claim
  exact (by unfold L291; decide : ¬ L291 Bool m0) (claim Bool m0 (by unfold L3623; decide))
#print axioms c3623_291_disprove

theorem c41_3588_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3588 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y z (op (op x y) z))
#print axioms c41_3588_prove

theorem c41_4238_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L4238 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (h v0 v0 v1)) (h v0 v2 v3))
  exact (derived2 x y (op (op z z) w) y)
#print axioms c41_4238_prove

theorem c3623_1394_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3623 A op → L1394 A op) := by
  intro claim
  exact (by unfold L1394; decide : ¬ L1394 Bool m0) (claim Bool m0 (by unfold L3623; decide))
#print axioms c3623_1394_disprove

theorem c41_3502_prove : (∀ (A : Type) (op : A → A → A), L41 A op → L3502 A op) := by
  intro A op h w x y z
  exact (h x y (op (op z z) w))
#print axioms c41_3502_prove

theorem c3623_779_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3623 A op → L779 A op) := by
  intro claim
  exact (by unfold L779; decide : ¬ L779 Bool m0) (claim Bool m0 (by unfold L3623; decide))
#print axioms c3623_779_disprove

theorem c344_3502_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L3502 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 v2) v3))
  exact (derived6 x x y (op (op z z) w))
#print axioms c344_3502_prove

theorem c3623_2824_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3623 A op → L2824 A op) := by
  intro claim
  exact (by unfold L2824; decide : ¬ L2824 Bool m0) (claim Bool m0 (by unfold L3623; decide))
#print axioms c3623_2824_disprove

theorem c344_4238_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L4238 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v0 v2) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v0 v2 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived1 v2 (op v0 v2) v3))
  exact (derived6 x y (op (op z z) w) y)
#print axioms c344_4238_prove

theorem c344_3588_prove : (∀ (A : Type) (op : A → A → A), L344 A op → L3588 A op) := by
  intro A op h x y z
  have derived2 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v2)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (h v3 (op v0 v3) v2))
  exact (derived2 x y z (op x y))
#print axioms c344_3588_prove

theorem c3623_2323_disprove : ¬ (∀ (A : Type) (op : A → A → A), L3623 A op → L2323 A op) := by
  intro claim
  exact (by unfold L2323; decide : ¬ L2323 Bool m0) (claim Bool m0 (by unfold L3623; decide))
#print axioms c3623_2323_disprove
