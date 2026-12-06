import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L337 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op y z))
def L346 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op z (op y x))
def L353 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op z w))
def L409 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z w) w)
def L611 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op y (op z (op w (op u w))))
def L775 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op (op z x) y)))
def L794 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op z (op (op w x) w)))
def L1499 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op z (op x y)))
def L1891 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y (op x x)) (op z y))
def L4060 (A : Type) (op : A → A → A) := ∀ u w x y z : A, (op x y) = (op (op z (op w u)) y)
def L4427 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op x y)) = (op (op z w) x)
def L4546 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x (op y z)) = (op (op z y) z)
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

theorem c409_337_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L337 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y y (op y z))
#print axioms c409_337_prove

theorem c337_4427_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L4427 A op) := by
  intro A op h w x y z
  exact (Eq.symm (h (op z w) x y))
#print axioms c337_4427_prove

theorem c409_4427_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L4427 A op) := fun A op h => c337_4427_prove A op (c409_337_prove A op h)
#print axioms c409_4427_prove

theorem c337_4060_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L4060 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  exact (derived1 x y (op z (op w u)))
#print axioms c337_4060_prove

theorem c409_4060_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L4060 A op) := fun A op h => c337_4060_prove A op (c409_337_prove A op h)
#print axioms c409_4060_prove

theorem c337_4546_prove : (∀ (A : Type) (op : A → A → A), L337 A op → L4546 A op) := by
  intro A op h x y z
  have step0 : (op x z) = (op z (op z x)) := h x z x
  have step1 : (op y z) = (op z (op z x)) := h y z x
  have step2 : (op x (op x z)) = (op x (op y z)) := congr (congrArg op rfl) (Eq.trans step0 (Eq.symm step1))
  have step3 : (op x x) = (op x (op x z)) := h x x z
  have step4 : (op x x) = (op x (op x x)) := h x x x
  have step5 : (op x (op x x)) = (op (op x x) (op (op x x) x)) := h x (op x x) x
  have step6 : (op (op x x) x) = (op x (op x x)) := h (op x x) x x
  have step7 : (op (op x (op y z)) (op x (op y z))) = (op (op x x) (op (op x x) x)) := congr (congrArg op (Eq.trans (Eq.symm step2) (Eq.symm step3))) (Eq.trans (Eq.trans (Eq.trans (Eq.symm step2) (Eq.symm step3)) step4) (Eq.symm step6))
  have step8 : (op (op x (op y z)) (op x (op y z))) = (op (op x (op y z)) (op (op x (op y z)) (op x (op y z)))) := h (op x (op y z)) (op x (op y z)) (op x (op y z))
  have step9 : (op z (op x (op y z))) = (op (op x (op y z)) (op (op x (op y z)) (op x (op y z)))) := h z (op x (op y z)) (op x (op y z))
  have step10 : (op z x) = (op x (op x x)) := h z x x
  have step11 : (op z (op x (op y z))) = (op z (op z x)) := congr (congrArg op rfl) (Eq.trans (Eq.trans (Eq.trans (Eq.symm step2) (Eq.symm step3)) step4) (Eq.symm step10))
  have step12 : (op (op z y) z) = (op z (op z x)) := h (op z y) z x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm step2) (Eq.symm step3)) step4) step5) (Eq.symm step7)) step8) (Eq.symm step9)) step11) (Eq.symm step12))
#print axioms c337_4546_prove

theorem c409_4546_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L4546 A op) := fun A op h => c337_4546_prove A op (c409_337_prove A op h)
#print axioms c409_4546_prove

theorem c353_4060_prove : (∀ (A : Type) (op : A → A → A), L353 A op → L4060 A op) := by
  intro A op h u w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y (op z (op w u)) y)
#print axioms c353_4060_prove

theorem c409_1499_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L1499 A op) := by
  intro claim
  exact (by unfold L1499; decide : ¬ L1499 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_1499_disprove

theorem c409_346_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L346 A op) := by
  intro A op h x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z (op y x))
#print axioms c409_346_prove

theorem c409_353_prove : (∀ (A : Type) (op : A → A → A), L409 A op → L353 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 v3) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v0 v1 v0))) (Eq.symm (h v0 v2 v3 v0)))
  exact (derived1 x y z (op z w))
#print axioms c409_353_prove

theorem c409_775_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L775 A op) := by
  intro claim
  exact (by unfold L775; decide : ¬ L775 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_775_disprove

theorem c346_4427_prove : (∀ (A : Type) (op : A → A → A), L346 A op → L4427 A op) := by
  intro A op h w x y z
  have derived1 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op (op v1 v0) v3)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (h v3 (op v1 v0) v2))
  have derived6 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v1 v2 (op v4 v3))))) (Eq.symm (derived1 v3 v4 v0 (op v2 v1))))
  exact (derived6 x x y (op z w) x)
#print axioms c346_4427_prove

theorem c409_794_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L794 A op) := by
  intro claim
  exact (by unfold L794; decide : ¬ L794 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_794_disprove

theorem c409_611_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L611 A op) := by
  intro claim
  exact (by unfold L611; decide : ¬ L611 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_611_disprove

theorem c409_1891_disprove : ¬ (∀ (A : Type) (op : A → A → A), L409 A op → L1891 A op) := by
  intro claim
  exact (by unfold L1891; decide : ¬ L1891 Bool m0) (claim Bool m0 (by unfold L409; decide))
#print axioms c409_1891_disprove
