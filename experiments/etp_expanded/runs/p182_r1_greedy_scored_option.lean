import Lean

set_option maxHeartbeats 2000000

set_option maxRecDepth 8192
def L171 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op y x) (op y z))
def L377 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x y) x)
def L384 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op y x) x)
def L390 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op y z) x)
def L555 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op y (op z (op y (op x y))))
def L675 (A : Type) (op : A → A → A) := ∀ w x y z : A, x = (op y (op x (op (op x z) w)))
def L2917 (A : Type) (op : A → A → A) := ∀ x y z : A, x = (op (op (op y (op x y)) z) z)
def L3509 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op x (op (op x x) y))
def L3711 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x x) (op x x))
def L3924 (A : Type) (op : A → A → A) := ∀ x y : A, (op x y) = (op (op x (op y x)) x)
def L4178 (A : Type) (op : A → A → A) := ∀ x y z : A, (op x y) = (op (op (op y z) y) x)
def L4551 (A : Type) (op : A → A → A) := ∀ w x y z : A, (op x (op y z)) = (op (op z z) w)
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

theorem c4551_675_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4551 A op → L675 A op) := by
  intro claim
  exact (by unfold L675; decide : ¬ L675 Bool m0) (claim Bool m0 (by unfold L4551; decide))
#print axioms c4551_675_disprove

theorem c4551_2917_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4551 A op → L2917 A op) := by
  intro claim
  exact (by unfold L2917; decide : ¬ L2917 Bool m0) (claim Bool m0 (by unfold L4551; decide))
#print axioms c4551_2917_disprove

theorem c4551_171_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4551 A op → L171 A op) := by
  intro claim
  exact (by unfold L171; decide : ¬ L171 Bool m0) (claim Bool m0 (by unfold L4551; decide))
#print axioms c4551_171_disprove

theorem c4551_555_disprove : ¬ (∀ (A : Type) (op : A → A → A), L4551 A op → L555 A op) := by
  intro claim
  exact (by unfold L555; decide : ¬ L555 Bool m0) (claim Bool m0 (by unfold L4551; decide))
#print axioms c4551_555_disprove

theorem c390_4178_prove : (∀ (A : Type) (op : A → A → A), L390 A op → L4178 A op) := by
  intro A op h x y z
  have derived4 : ∀ v0 v1 v2 v3 : A, (op (op (op v0 v1) v2) v3) = (op v3 v2) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v3)) (h v2 v0 v1))) (Eq.symm (h v3 v2 v0)))
  exact (Eq.symm (derived4 y z y x))
#print axioms c390_4178_prove

theorem c390_3711_prove : (∀ (A : Type) (op : A → A → A), L390 A op → L3711 A op) := by
  intro A op h x y
  have step0 : (op x y) = (op (op y x) x) := h x y x
  have step1 : (op y x) = (op (op x x) y) := h y x x
  have step2 : (op (op (op x x) y) x) = (op (op y x) x) := congr (congrArg op (Eq.symm step1)) rfl
  have step3 : (op x (op x x)) = (op (op (op x x) y) x) := h x (op x x) y
  have step4 : (op x (op x x)) = (op (op (op x x) x) x) := h x (op x x) x
  have step5 : (op x x) = (op (op x x) x) := h x x x
  have step6 : (op (op (op x x) x) x) = (op (op x x) x) := congr (congrArg op (Eq.symm step5)) rfl
  have step7 : (op (op x x) x) = (op (op x x) (op x x)) := h (op x x) x x
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 (Eq.symm step2)) (Eq.symm step3)) step4) step6) step7)
#print axioms c390_3711_prove

theorem c390_3924_prove : (∀ (A : Type) (op : A → A → A), L390 A op → L3924 A op) := by
  intro A op h x y
  have step0 : (op x y) = (op (op y y) x) := h x y y
  have step1 : (op y y) = (op (op y x) y) := h y y x
  have step2 : (op (op y y) x) = (op (op (op y x) y) x) := congr (congrArg op step1) rfl
  have step3 : (op x (op y x)) = (op (op (op y x) y) x) := h x (op y x) y
  have step4 : (op x (op y x)) = (op (op (op y x) x) x) := h x (op y x) x
  have step5 : (op x y) = (op (op y x) x) := h x y x
  have step6 : (op (op x y) x) = (op (op (op y x) x) x) := congr (congrArg op step5) rfl
  have step7 : (op x x) = (op (op x y) x) := h x x y
  have step8 : (op x x) = (op (op x (op y x)) x) := h x x (op y x)
  exact (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans step0 step2) (Eq.symm step3)) step4) (Eq.symm step6)) (Eq.symm step7)) step8)
#print axioms c390_3924_prove

theorem c390_3509_prove : (∀ (A : Type) (op : A → A → A), L390 A op → L3509 A op) := by
  intro A op h x y
  have derived2 : ∀ v0 v1 v2 v3 : A, (op (op v0 v1) v2) = (op v2 (op v1 v3)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (congrArg (fun hole => (op hole v2)) (Eq.symm (h v0 v1 v3)))) (Eq.symm (h v2 (op v1 v3) v0)))
  have derived5 : ∀ v0 v1 v2 v3 : A, (op v0 v1) = (op v0 (op v2 v3)) := fun v0 v1 v2 v3 => (Eq.trans (Eq.symm (Eq.symm (h v0 v1 v2))) (derived2 v1 v2 v0 v3))
  exact (derived5 x y (op x x) y)
#print axioms c390_3509_prove
