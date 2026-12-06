import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L46 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z w)
def L339 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op y (op z y))
def L349 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y w))
def L1391 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op (op (op z z) z) x))
def L3020 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z z)) w) y)
def L3036 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op (op (op y (op z w)) z) z)
def L3246 (A : Type) (op : A → A → A) := ∀ u w x y z : A, x = (op (op (op (op y z) w) w) u)
def L3409 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op z (op y (op w y)))
def L3659 (A : Type) (op : A → A → A) := ∀ x : A, (op x x) = (op (op x x) (op x x))
def L3720 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op x x) (op z w))
def L4054 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x y) = (op (op z (op w w)) x)
def L4276 (A : Type) (op : A → A → A) := ∀ x y : A, (op x (op x x)) = (op y (op y y))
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

theorem c4054_339_prove : (∀ (A : Type) (op : A → A → A), L4054 A op → L339 A op) := by
  intro A op h x y z
  have step0 : (op x y) = (op (op x (op x x)) x) := h x x y x
  have step1 : (op x x) = (op (op x (op x x)) x) := h x x x x
  have step2 : (op x (op x x)) = (op (op x (op x x)) x) := h x x (op x x) x
  have step3 : (op (op x x) x) = (op (op x (op x x)) x) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step4 : (op (op x x) x) = (op (op x (op x x)) (op x x)) := h x (op x x) x x
  have step5 : (op (op x x) y) = (op (op x (op x x)) (op x x)) := h x (op x x) y x
  have step6 : (op (op x x) y) = (op (op x (op x x)) y) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step7 : (op y (op z y)) = (op (op x (op x x)) y) := h x y (op z y) x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step5)) step6) (Eq.symm step7))
#print axioms c4054_339_prove

theorem c339_3659_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L3659 A op) := by
  intro A op h x
  have derived1 : ∀ v0 v1 v2 : A, (op v0 v1) = (op v2 v1) := fun v0 v1 v2 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v0))) (Eq.symm (h v2 v1 v0)))
  have derived6 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v2 (op v3 v1)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v3))) (derived1 v1 (op v3 v1) v2))
  exact (derived6 x x (op x x) x)
#print axioms c339_3659_prove

theorem c4054_3659_prove : (∀ (A : Type) (op : A → A → A), L4054 A op → L3659 A op) := fun A op h => c339_3659_prove A op (c4054_339_prove A op h)
#print axioms c4054_3659_prove

theorem c339_3409_prove : (∀ (A : Type) (op : A → A → A), L339 A op → L3409 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op y (op w y)) := h x y w
  have step1 : (op y (op w y)) = (op (op w y) (op y (op w y))) := h y (op w y) y
  have step2 : (op w y) = (op y (op w y)) := h w y w
  have step3 : (op y (op y (op w y))) = (op y (op w y)) := congr (congrArg op rfl) (Eq.symm step2)
  have step4 : (op (op w y) (op y (op w y))) = (op (op y (op w y)) (op y (op y (op w y)))) := congr (congrArg op step2) (Eq.symm step3)
  have step5 : (op z (op y (op w y))) = (op (op y (op w y)) (op y (op y (op w y)))) := h z (op y (op w y)) y
  exact (Eq.trans (Eq.trans (Eq.trans step0 step1) step4) (Eq.symm step5))
#print axioms c339_3409_prove

theorem c4054_3409_prove : (∀ (A : Type) (op : A → A → A), L4054 A op → L3409 A op) := fun A op h => c339_3409_prove A op (c4054_339_prove A op h)
#print axioms c4054_3409_prove

theorem c4054_4276_prove : (∀ (A : Type) (op : A → A → A), L4054 A op → L4276 A op) := by
  intro A op h x y
  have step0 : (op x (op x x)) = (op (op x (op x x)) x) := h x x (op x x) x
  have step1 : (op x x) = (op (op x (op x x)) x) := h x x x x
  have step2 : (op (op x x) x) = (op (op x (op x x)) x) := congr (congrArg op (Eq.trans step1 (Eq.symm step0))) rfl
  have step3 : (op (op x x) x) = (op (op x (op x x)) (op x x)) := h x (op x x) x x
  have step4 : (op (op x x) y) = (op (op x (op x x)) (op x x)) := h x (op x x) y x
  have step5 : (op (op x x) y) = (op (op x (op x x)) y) := congr (congrArg op (Eq.trans step1 (Eq.symm step0))) rfl
  have step6 : (op y (op y y)) = (op (op x (op x x)) y) := h x y (op y y) x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step2)) step3) (Eq.symm step4)) step5) (Eq.symm step6))
#print axioms c4054_4276_prove

theorem c4054_3036_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4054 A op → L3036 A op) := by
  intro claim
  exact (by unfold L3036; decide : ¬ L3036 Bool m0) (claim Bool m0 (by unfold L4054; decide))
#print axioms c4054_3036_disprove

theorem c4054_349_prove : (∀ (A : Type) (op : A → A → A), L4054 A op → L349 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op (op w (op w w)) x) := h w x y w
  have step1 : (op w w) = (op (op w (op w w)) w) := h w w w w
  have step2 : (op w (op w w)) = (op (op w (op w w)) w) := h w w (op w w) w
  have step3 : (op (op w w) x) = (op (op w (op w w)) x) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step4 : (op (op w w) x) = (op (op w (op w w)) (op w w)) := h w (op w w) x w
  have step5 : (op (op w w) w) = (op (op w (op w w)) (op w w)) := h w (op w w) w w
  have step6 : (op (op w w) w) = (op (op w (op w w)) w) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step7 : (op w w) = (op (op z (op y y)) w) := h y w w z
  have step8 : (op y y) = (op (op w (op w w)) y) := h w y y w
  have step9 : (op y w) = (op (op w (op w w)) y) := h w y w w
  have step10 : (op z (op y y)) = (op z (op y w)) := congr (congrArg op rfl) (Eq.trans step8 (Eq.symm step9))
  have step11 : (op (op z (op y w)) w) = (op (op z (op y y)) w) := congr (congrArg op (Eq.symm step10)) rfl
  have step12 : (op (op z (op y w)) w) = (op (op (op z (op y w)) (op (op z (op y w)) (op z (op y w)))) (op z (op y w))) := h (op z (op y w)) (op z (op y w)) w (op z (op y w))
  have step13 : (op (op z (op y w)) z) = (op (op (op z (op y w)) (op (op z (op y w)) (op z (op y w)))) (op z (op y w))) := h (op z (op y w)) (op z (op y w)) z (op z (op y w))
  have step14 : (op (op z (op y w)) z) = (op (op z (op y y)) z) := congr (congrArg op (Eq.symm step10)) rfl
  have step15 : (op z (op y w)) = (op (op z (op y y)) z) := h y z (op y w) z
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step5)) step6) (Eq.symm step1)) step7) (Eq.symm step11)) step12) (Eq.symm step13)) step14) (Eq.symm step15))
#print axioms c4054_349_prove

theorem c349_3720_prove : (∀ (A : Type) (op : A → A → A), L349 A op → L3720 A op) := by
  intro A op h w x y z
  have derived2 : ∀ v0 v1 v2 v3 v4 : A, (op v0 (op v1 v2)) = (op v3 v4) := fun v0 v1 v2 v3 v4 => (Eq.trans (Eq.symm (congrArg (fun hole => (op v0 hole)) (Eq.symm (h v0 v1 v2 v4)))) (Eq.symm (h (op v2 v0) v3 v4 v0)))
  exact (Eq.symm (derived2 (op x x) z w x y))
#print axioms c349_3720_prove

theorem c4054_3720_prove : (∀ (A : Type) (op : A → A → A), L4054 A op → L3720 A op) := fun A op h => c349_3720_prove A op (c4054_349_prove A op h)
#print axioms c4054_3720_prove

theorem c4054_1391_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4054 A op → L1391 A op) := by
  intro claim
  exact (by unfold L1391; decide : ¬ L1391 Bool m0) (claim Bool m0 (by unfold L4054; decide))
#print axioms c4054_1391_disprove

theorem c46_4276_prove : (∀ (A : Type) (op : A → A → A), L46 A op → L4276 A op) := by
  intro A op h x y
  exact (h (op y y) x (op x x) y)
#print axioms c46_4276_prove

theorem c4054_3020_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4054 A op → L3020 A op) := by
  intro claim
  exact (by unfold L3020; decide : ¬ L3020 Bool m0) (claim Bool m0 (by unfold L4054; decide))
#print axioms c4054_3020_disprove

theorem c4054_46_prove : (∀ (A : Type) (op : A → A → A), L4054 A op → L46 A op) := by
  intro A op h w x y z
  have step0 : (op x y) = (op (op w (op w w)) x) := h w x y w
  have step1 : (op w w) = (op (op w (op w w)) w) := h w w w w
  have step2 : (op w (op w w)) = (op (op w (op w w)) w) := h w w (op w w) w
  have step3 : (op (op w w) x) = (op (op w (op w w)) x) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step4 : (op (op w w) x) = (op (op w (op w w)) (op w w)) := h w (op w w) x w
  have step5 : (op (op w (op w w)) (op w w)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans step2 (Eq.symm step1))) rfl
  have step6 : (op (op w w) w) = (op (op w (op w w)) (op w w)) := h w (op w w) w w
  have step7 : (op (op w w) w) = (op (op w (op w w)) w) := congr (congrArg op (Eq.trans step1 (Eq.symm step2))) rfl
  have step8 : (op (op x y) (op x y)) = (op (op w w) (op w w)) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step6)) step7) (Eq.symm step1))) (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step6)) step7) (Eq.symm step1))
  have step9 : (op (op x y) (op x y)) = (op (op (op x y) (op (op x y) (op x y))) (op x y)) := h (op x y) (op x y) (op x y) (op x y)
  have step10 : (op (op x y) z) = (op (op (op x y) (op (op x y) (op x y))) (op x y)) := h (op x y) (op x y) z (op x y)
  have step11 : (op (op x y) z) = (op (op w (op w w)) z) := congr (congrArg op (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) (Eq.symm step6)) step7) (Eq.symm step2))) rfl
  have step12 : (op z w) = (op (op w (op w w)) z) := h w z w w
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step3)) step4) step5) (Eq.symm step8)) step9) (Eq.symm step10)) step11) (Eq.symm step12))
#print axioms c4054_46_prove

theorem c4054_3246_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4054 A op → L3246 A op) := by
  intro claim
  exact (by unfold L3246; decide : ¬ L3246 Bool m0) (claim Bool m0 (by unfold L4054; decide))
#print axioms c4054_3246_disprove
